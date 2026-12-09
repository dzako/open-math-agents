import OMAStatements.S_mo_97700

namespace Mo97700Proof

open OMA.S_mo_97700 Filter
open scoped BigOperators Topology

/-! ## Section 1: Basic Digit and Halton Sequence Lemmas -/

lemma halton_eq_sum_of_le {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (hbase : ∀ i, 2 ≤ base i) (hperm : ValidDigitMaps base perm)
    (n : ℕ) (i : Fin d) {K : ℕ} (hK : (Nat.digits (base i) n).length ≤ K) :
    halton base perm n i =
      ∑ j ∈ Finset.range K,
        (perm i j (n / base i ^ j % base i) : ℝ) / (base i : ℝ) ^ (j + 1) := by
  unfold halton
  refine Finset.sum_subset (Finset.range_mono hK) ?_
  intro j _ hj
  rw [Finset.mem_range, not_lt] at hj
  have hb1 : 1 < base i := by have := hbase i; omega
  have hlt : n < base i ^ j := by
    have h1 : n < base i ^ (Nat.digits (base i) n).length := Nat.lt_base_pow_length_digits hb1
    exact lt_of_lt_of_le h1 (Nat.pow_le_pow_right (by omega) hj)
  rw [Nat.div_eq_of_lt hlt, Nat.zero_mod, (hperm i j).1]
  simp

lemma perm_lt_base {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (hbase : ∀ i, 2 ≤ base i) (hperm : ValidDigitMaps base perm)
    (i : Fin d) (j x : ℕ) (hx : x < base i) :
    perm i j x < base i := by
  have h := (hperm i j).2.mapsTo hx
  simpa [Set.mem_Iio] using h

lemma sum_geom_tail (b : ℝ) (hb : 1 < b) (e K : ℕ) (heK : e ≤ K) :
    ∑ j ∈ Finset.Ico e K, (b - 1) / b ^ (j + 1) = 1 / b ^ e - 1 / b ^ K := by
  induction K, heK using Nat.le_induction with
  | base => simp
  | succ k hek ih =>
    rw [Finset.sum_Ico_succ_top hek, ih]
    have hb0 : b ≠ 0 := by linarith
    have hbk : b ^ k ≠ 0 := pow_ne_zero k hb0
    rw [pow_succ]
    field_simp [hb0, hbk]
    ring

lemma halton_nonneg {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (n : ℕ) (i : Fin d) :
    0 ≤ halton base perm n i := by
  unfold halton
  refine Finset.sum_nonneg fun j _ => ?_
  positivity

lemma halton_lt_one {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (hbase : ∀ i, 2 ≤ base i) (hperm : ValidDigitMaps base perm)
    (n : ℕ) (i : Fin d) :
    halton base perm n i < 1 := by
  unfold halton
  set b : ℝ := (base i : ℝ)
  have hb1 : (1 : ℝ) < b := by
    have := hbase i; exact show (1 : ℝ) < (base i : ℝ) by exact_mod_cast (show 1 < base i by omega)
  have hb0 : (0 : ℝ) < b := by linarith
  have hle :
      ∑ j ∈ Finset.range (Nat.digits (base i) n).length,
        (perm i j (n / base i ^ j % base i) : ℝ) / b ^ (j + 1) ≤
      ∑ j ∈ Finset.range (Nat.digits (base i) n).length,
        (b - 1) / b ^ (j + 1) := by
    refine Finset.sum_le_sum fun j _ => ?_
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hlt : perm i j (n / base i ^ j % base i) < base i :=
      perm_lt_base base perm hbase hperm i j _ (Nat.mod_lt _ (by have := hbase i; omega))
    have hcast : (perm i j (n / base i ^ j % base i) : ℝ) + 1 ≤ (base i : ℝ) := by exact_mod_cast hlt
    linarith
  have hsum :
      ∑ j ∈ Finset.range (Nat.digits (base i) n).length, (b - 1) / b ^ (j + 1) =
        1 - 1 / b ^ (Nat.digits (base i) n).length := by
    have h := sum_geom_tail b hb1 0 (Nat.digits (base i) n).length (Nat.zero_le _)
    simpa [Nat.Ico_zero_eq_range] using h
  have hpos : (0 : ℝ) < 1 / b ^ (Nat.digits (base i) n).length := by positivity
  linarith

/-- The integer formed by the first `e` permuted digits of `n` in base `base i` (in reverse order,
so that `halton base perm n i ∈ [prefixVal / b^e, (prefixVal + 1) / b^e)`). -/
def prefixVal {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (i : Fin d) (e n : ℕ) : ℕ :=
  ∑ j ∈ Finset.range e, perm i j (n / base i ^ j % base i) * base i ^ (e - 1 - j)

lemma prefixVal_lt {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (hbase : ∀ i, 2 ≤ base i) (hperm : ValidDigitMaps base perm)
    (i : Fin d) (e n : ℕ) :
    prefixVal base perm i e n < base i ^ e := by
  unfold prefixVal
  have hb0 : 0 < base i := by have := hbase i; omega
  have h1 : ∀ k ≤ e,
      ∑ j ∈ Finset.range k, perm i j (n / base i ^ j % base i) * base i ^ (e - 1 - j) +
        base i ^ (e - k) ≤ base i ^ e := by
    intro k hk
    induction k with
    | zero => simp [Nat.mod_one]
    | succ k ih =>
      rw [Finset.sum_range_succ]
      have hlt : perm i k (n / base i ^ k % base i) < base i :=
        perm_lt_base base perm hbase hperm i k _ (Nat.mod_lt _ hb0)
      have hstep :
          perm i k (n / base i ^ k % base i) * base i ^ (e - 1 - k) + base i ^ (e - (k + 1)) ≤
            base i ^ (e - k) := by
        have heq : e - (k + 1) = e - 1 - k := by omega
        have hpow : base i ^ (e - k) = base i * base i ^ (e - 1 - k) := by
          rw [← pow_succ', show e - 1 - k + 1 = e - k by omega]
        rw [heq, hpow]
        have : perm i k (n / base i ^ k % base i) + 1 ≤ base i := hlt
        nlinarith [Nat.zero_le (base i ^ (e - 1 - k))]
      have ih' := ih (by omega)
      omega
  have h := h1 e le_rfl
  rw [Nat.sub_self, pow_zero] at h
  omega

lemma prefixVal_mod {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (i : Fin d) (e n : ℕ) :
    prefixVal base perm i e (n % base i ^ e) = prefixVal base perm i e n := by
  unfold prefixVal
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  congr 2
  have hdvd : base i ^ (j + 1) ∣ base i ^ e := pow_dvd_pow (base i) (by omega)
  have h1 : (n % base i ^ e) % base i ^ (j + 1) = n % base i ^ (j + 1) :=
    Nat.mod_mod_of_dvd n hdvd
  have h2 : ∀ m : ℕ, m / base i ^ j % base i = (m % base i ^ (j + 1)) / base i ^ j := by
    intro m
    rw [pow_succ, Nat.mod_mul_right_div_self]
  rw [h2, h2, h1]

lemma halton_prefix_bounds {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (hbase : ∀ i, 2 ≤ base i) (hperm : ValidDigitMaps base perm)
    (i : Fin d) (e n : ℕ) :
    (prefixVal base perm i e n : ℝ) / (base i : ℝ) ^ e ≤ halton base perm n i ∧
      halton base perm n i < ((prefixVal base perm i e n : ℝ) + 1) / (base i : ℝ) ^ e := by
  set K := max e (Nat.digits (base i) n).length
  have heK : e ≤ K := le_max_left _ _
  have hlenK : (Nat.digits (base i) n).length ≤ K := le_max_right _ _
  rw [halton_eq_sum_of_le base perm hbase hperm n i hlenK]
  have hsplit :
      ∑ j ∈ Finset.range K, (perm i j (n / base i ^ j % base i) : ℝ) / (base i : ℝ) ^ (j + 1) =
        (∑ j ∈ Finset.range e, (perm i j (n / base i ^ j % base i) : ℝ) / (base i : ℝ) ^ (j + 1)) +
        ∑ j ∈ Finset.Ico e K, (perm i j (n / base i ^ j % base i) : ℝ) / (base i : ℝ) ^ (j + 1) := by
    rw [← Finset.sum_range_add_sum_Ico _ heK]
  rw [hsplit]
  set b : ℝ := (base i : ℝ)
  have hb1 : (1 : ℝ) < b := by have := hbase i; exact show (1 : ℝ) < (base i : ℝ) by exact_mod_cast (show 1 < base i by omega)
  have hb0 : (0 : ℝ) < b := by linarith
  have hpref :
      ∑ j ∈ Finset.range e, (perm i j (n / base i ^ j % base i) : ℝ) / b ^ (j + 1) =
        (prefixVal base perm i e n : ℝ) / b ^ e := by
    unfold prefixVal
    push_cast
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_range] at hj
    have hpow : b ^ e = b ^ (j + 1) * b ^ (e - 1 - j) := by
      rw [← pow_add]; congr 1; omega
    have hne : b ^ (e - 1 - j) ≠ 0 := pow_ne_zero _ (ne_of_gt hb0)
    rw [hpow, mul_div_mul_right _ _ hne]
  rw [hpref]
  constructor
  · have htail_nn :
        0 ≤ ∑ j ∈ Finset.Ico e K, (perm i j (n / base i ^ j % base i) : ℝ) / b ^ (j + 1) :=
      Finset.sum_nonneg fun j _ => by positivity
    linarith
  · have htail_lt :
        ∑ j ∈ Finset.Ico e K, (perm i j (n / base i ^ j % base i) : ℝ) / b ^ (j + 1) <
          1 / b ^ e := by
      have hle :
          ∑ j ∈ Finset.Ico e K, (perm i j (n / base i ^ j % base i) : ℝ) / b ^ (j + 1) ≤
            ∑ j ∈ Finset.Ico e K, (b - 1) / b ^ (j + 1) := by
        refine Finset.sum_le_sum fun j _ => ?_
        refine div_le_div_of_nonneg_right ?_ (by positivity)
        have hlt : perm i j (n / base i ^ j % base i) < base i :=
          perm_lt_base base perm hbase hperm i j _ (Nat.mod_lt _ (by have := hbase i; omega))
        have hcast : (perm i j (n / base i ^ j % base i) : ℝ) + 1 ≤ (base i : ℝ) := by exact_mod_cast hlt
        linarith
      rw [sum_geom_tail b hb1 e K heK] at hle
      have hpos : (0 : ℝ) < 1 / b ^ K := by positivity
      linarith
    rw [add_div]
    linarith

lemma halton_in_interval_iff {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (hbase : ∀ i, 2 ≤ base i) (hperm : ValidDigitMaps base perm)
    (i : Fin d) (e a n : ℕ) :
    ((a : ℝ) / (base i : ℝ) ^ e ≤ halton base perm n i ∧
      halton base perm n i < ((a : ℝ) + 1) / (base i : ℝ) ^ e) ↔
      prefixVal base perm i e n = a := by
  have ⟨hlo, hhi⟩ := halton_prefix_bounds base perm hbase hperm i e n
  have hbe : (0 : ℝ) < (base i : ℝ) ^ e := by
    have := hbase i
    have : (0 : ℝ) < (base i : ℝ) := by exact_mod_cast (show 0 < base i by omega)
    positivity
  constructor
  · rintro ⟨h1, h2⟩
    have hlt1 : (a : ℝ) < (prefixVal base perm i e n : ℝ) + 1 := by
      have := lt_of_le_of_lt h1 hhi
      exact (div_lt_div_iff_of_pos_right hbe).mp this
    have hlt2 : (prefixVal base perm i e n : ℝ) < (a : ℝ) + 1 := by
      have := lt_of_le_of_lt hlo h2
      exact (div_lt_div_iff_of_pos_right hbe).mp this
    have hn1 : a < prefixVal base perm i e n + 1 := by exact_mod_cast hlt1
    have hn2 : prefixVal base perm i e n < a + 1 := by exact_mod_cast hlt2
    omega
  · rintro rfl
    exact ⟨hlo, hhi⟩

/-- `prefixVal` induces a bijection on `Fin (base i ^ e)`. -/
lemma prefixVal_bijective {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (hbase : ∀ i, 2 ≤ base i) (hperm : ValidDigitMaps base perm)
    (i : Fin d) (e : ℕ) :
    Function.Bijective (fun x : Fin (base i ^ e) =>
      (⟨prefixVal base perm i e x.val, prefixVal_lt base perm hbase hperm i e x.val⟩ :
        Fin (base i ^ e))) := by
  refine Finite.injective_iff_bijective.mp ?_
  intro x y hxy
  have hval : prefixVal base perm i e x.val = prefixVal base perm i e y.val :=
    congrArg Fin.val hxy
  -- First show all first `e` permuted digits agree, hence all first `e` digits agree!
  have hdig : ∀ j < e, x.val / base i ^ j % base i = y.val / base i ^ j % base i := by
    have hperm_eq : ∀ j < e,
        perm i j (x.val / base i ^ j % base i) = perm i j (y.val / base i ^ j % base i) := by
      -- Prove by strong induction on j using base-b uniqueness of prefixVal!
      intro j hj
      induction j using Nat.strong_induction_on with
      | h j ih =>
        have hrem : ∀ z : ℕ,
            prefixVal base perm i e z =
              (∑ l ∈ Finset.range j, perm i l (z / base i ^ l % base i) * base i ^ (e - 1 - l)) +
              perm i j (z / base i ^ j % base i) * base i ^ (e - 1 - j) +
              ∑ l ∈ Finset.Ico (j + 1) e, perm i l (z / base i ^ l % base i) * base i ^ (e - 1 - l) := by
          intro z
          unfold prefixVal
          rw [← Finset.sum_range_add_sum_Ico _ (show j + 1 ≤ e by omega), Finset.sum_range_succ]
        have htail_lt : ∀ z : ℕ,
            ∑ l ∈ Finset.Ico (j + 1) e, perm i l (z / base i ^ l % base i) * base i ^ (e - 1 - l) <
              base i ^ (e - 1 - j) := by
          intro z
          have hb0 : 0 < base i := by have := hbase i; omega
          -- Same inductive bound on tail
          suffices ∀ m, j + 1 ≤ m → m ≤ e →
              (∑ l ∈ Finset.Ico (j + 1) m, perm i l (z / base i ^ l % base i) * base i ^ (e - 1 - l)) +
                base i ^ (e - m) ≤ base i ^ (e - 1 - j) by
            have h := this e (by omega) le_rfl
            rw [Nat.sub_self, pow_zero] at h
            omega
          intro m hjm hme
          induction m, hjm using Nat.le_induction with
          | base => simp [show e - (j + 1) = e - 1 - j by omega]
          | succ k hjk ihk =>
            rw [Finset.sum_Ico_succ_top hjk]
            have hlt : perm i k (z / base i ^ k % base i) < base i :=
              perm_lt_base base perm hbase hperm i k _ (Nat.mod_lt _ hb0)
            have hstep :
                perm i k (z / base i ^ k % base i) * base i ^ (e - 1 - k) + base i ^ (e - (k + 1)) ≤
                  base i ^ (e - k) := by
              have heq : e - (k + 1) = e - 1 - k := by omega
              have hpow : base i ^ (e - k) = base i * base i ^ (e - 1 - k) := by
                rw [← pow_succ', show e - 1 - k + 1 = e - k by omega]
              rw [heq, hpow]
              have : perm i k (z / base i ^ k % base i) + 1 ≤ base i := hlt
              nlinarith [Nat.zero_le (base i ^ (e - 1 - k))]
            have := ihk (by omega)
            omega
        have hpref_eq :
            ∑ l ∈ Finset.range j, perm i l (x.val / base i ^ l % base i) * base i ^ (e - 1 - l) =
            ∑ l ∈ Finset.range j, perm i l (y.val / base i ^ l % base i) * base i ^ (e - 1 - l) := by
          refine Finset.sum_congr rfl fun l hl => ?_
          rw [Finset.mem_range] at hl
          rw [ih l hl (by omega)]
        rw [hrem x.val, hrem y.val, hpref_eq] at hval
        have hcancel :
            perm i j (x.val / base i ^ j % base i) * base i ^ (e - 1 - j) +
              ∑ l ∈ Finset.Ico (j + 1) e, perm i l (x.val / base i ^ l % base i) * base i ^ (e - 1 - l) =
            perm i j (y.val / base i ^ j % base i) * base i ^ (e - 1 - j) +
              ∑ l ∈ Finset.Ico (j + 1) e, perm i l (y.val / base i ^ l % base i) * base i ^ (e - 1 - l) := by
          omega
        have htx := htail_lt x.val
        have hty := htail_lt y.val
        have hpos : 0 < base i ^ (e - 1 - j) := pow_pos (by have := hbase i; omega) _
        have hdiv := congrArg (· / base i ^ (e - 1 - j)) hcancel
        rw [add_comm _ (∑ l ∈ Finset.Ico (j + 1) e, _), add_comm _ (∑ l ∈ Finset.Ico (j + 1) e, _),
            Nat.add_mul_div_right _ _ hpos, Nat.add_mul_div_right _ _ hpos,
            Nat.div_eq_of_lt htx, Nat.div_eq_of_lt hty, zero_add, zero_add] at hdiv
        exact hdiv
    intro j hj
    have hb0 : 0 < base i := by have := hbase i; omega
    exact (hperm i j).2.injOn
      (Set.mem_Iio.mpr (Nat.mod_lt _ hb0))
      (Set.mem_Iio.mpr (Nat.mod_lt _ hb0))
      (hperm_eq j hj)
  -- Now recover x.val = y.val from equality of all base-b digits below e
  ext
  suffices ∀ k ≤ e, x.val % base i ^ k = y.val % base i ^ k by
    have h := this e le_rfl
    rwa [Nat.mod_eq_of_lt x.isLt, Nat.mod_eq_of_lt y.isLt] at h
  intro k hk
  induction k with
  | zero => simp [Nat.mod_one]
  | succ k ih =>
    have hprev := ih (by omega)
    have hdk := hdig k (by omega)
    have hsplit : ∀ m : ℕ, m % base i ^ (k + 1) = m % base i ^ k + base i ^ k * (m / base i ^ k % base i) := by
      intro m
      rw [pow_succ, Nat.mod_mul]
    rw [hsplit x.val, hsplit y.val, hprev, hdk]

/-! ## Section 2: Part 1a — Elementary Box Periodicity via CRT -/

/-- General CRT for a Finset of pairwise coprime moduli. -/
lemma finset_crt {ι : Type*} [DecidableEq ι] (s : Finset ι) (m r : ι → ℕ)
    (hm : ∀ i ∈ s, 0 < m i)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j)) :
    ∃ c < ∏ i ∈ s, m i, ∀ k : ℕ,
      (∀ i ∈ s, k % m i = r i % m i) ↔ k % (∏ i ∈ s, m i) = c := by
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨0, by simp, fun k => by simp [Nat.mod_one]⟩
  | @insert a s ha ih =>
    have hms : ∀ i ∈ s, 0 < m i := fun i hi => hm i (Finset.mem_insert_of_mem hi)
    have hcops : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (m i) (m j) :=
      fun i hi j hj hij => hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij
    obtain ⟨cs, hcs_lt, hcs⟩ := ih hms hcops
    have hcop_a : Nat.Coprime (m a) (∏ i ∈ s, m i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    let cr := Nat.chineseRemainder hcop_a (r a) cs
    have hma_pos : 0 < m a := hm a (Finset.mem_insert_self a s)
    have hms_pos : 0 < ∏ i ∈ s, m i := Finset.prod_pos hms
    have hprod_pos : 0 < m a * ∏ i ∈ s, m i := Nat.mul_pos hma_pos hms_pos
    refine ⟨cr.val % (m a * ∏ i ∈ s, m i), ?_, ?_⟩
    · rw [Finset.prod_insert ha]
      exact Nat.mod_lt _ hprod_pos
    · intro k
      rw [Finset.prod_insert ha]
      have hcr_a : (cr.val % (m a * ∏ i ∈ s, m i)) % m a = r a % m a := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)]
        exact cr.property.1
      have hcr_s : (cr.val % (m a * ∏ i ∈ s, m i)) % (∏ i ∈ s, m i) = cs := by
        rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)]
        have := cr.property.2
        rwa [Nat.ModEq, Nat.mod_eq_of_lt hcs_lt] at this
      constructor
      · intro hall
        have hk_a : k ≡ cr.val % (m a * ∏ i ∈ s, m i) [MOD m a] := by
          rw [Nat.ModEq, hcr_a]
          exact hall a (Finset.mem_insert_self a s)
        have hk_s : k ≡ cr.val % (m a * ∏ i ∈ s, m i) [MOD ∏ i ∈ s, m i] := by
          rw [Nat.ModEq, hcr_s]
          exact (hcs k).mp (fun i hi => hall i (Finset.mem_insert_of_mem hi))
        have hk_prod : k ≡ cr.val % (m a * ∏ i ∈ s, m i) [MOD m a * ∏ i ∈ s, m i] :=
          (Nat.modEq_and_modEq_iff_modEq_mul hcop_a).mp ⟨hk_a, hk_s⟩
        rw [Nat.ModEq, Nat.mod_eq_of_lt (Nat.mod_lt _ hprod_pos)] at hk_prod
        exact hk_prod
      · intro hmod i hi
        rw [Finset.mem_insert] at hi
        rcases hi with rfl | his
        · have h1 := congrArg (· % m i) hmod
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_right _ _)] at h1
          rw [h1, hcr_a]
        · have h1 := congrArg (· % ∏ j ∈ s, m j) hmod
          rw [Nat.mod_mod_of_dvd _ (dvd_mul_left _ _)] at h1
          rw [hcr_s] at h1
          exact (hcs k).mpr h1 i his

lemma leaped_inElementaryBox_iff {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (r L : ℕ) (hbase : ∀ i, 2 ≤ base i)
    (hpair : ∀ i j, i ≠ j → Nat.Coprime (base i) (base j))
    (hperm : ValidDigitMaps base perm)
    (hLcop : ∀ i, Nat.Coprime (base i) L)
    (a e : Fin d → ℕ) (ha : ∀ i, a i < base i ^ e i) :
    let M := ∏ i, base i ^ e i
    ∃ c : Fin M, ∀ k : ℕ,
      InElementaryBox base a e (leaped base perm r L k) ↔ k % M = c.val := by
  intro M
  -- For each i, find unique residue c_i mod base i ^ e i
  have hex_i : ∀ i : Fin d, ∃ ci : ℕ, ∀ k : ℕ,
      prefixVal base perm i (e i) (r + L * k) = a i ↔ k % base i ^ e i = ci % base i ^ e i := by
    intro i
    obtain ⟨u, hu⟩ := (prefixVal_bijective base perm hbase hperm i (e i)).2 ⟨a i, ha i⟩
    have hu_val : prefixVal base perm i (e i) u.val = a i := congrArg Fin.val hu
    have hcop_pow : Nat.Coprime L (base i ^ e i) := (hLcop i).symm.pow_right (e i)
    have hpow_pos : 0 < base i ^ e i := pow_pos (by have := hbase i; omega) _
    haveI : NeZero (base i ^ e i) := ⟨Nat.ne_of_gt hpow_pos⟩
    let Linv : ZMod (base i ^ e i) := (ZMod.unitOfCoprime L hcop_pow)⁻¹
    let ciZ : ZMod (base i ^ e i) := Linv * ((u.val : ZMod (base i ^ e i)) - (r : ZMod (base i ^ e i)))
    refine ⟨ciZ.val, fun k => ?_⟩
    have hstep1 : prefixVal base perm i (e i) (r + L * k) = a i ↔ (r + L * k) % base i ^ e i = u.val := by
      rw [← prefixVal_mod base perm i (e i) (r + L * k)]
      constructor
      · intro h
        let xFin : Fin (base i ^ e i) := ⟨(r + L * k) % base i ^ e i, Nat.mod_lt _ hpow_pos⟩
        have hinj := (prefixVal_bijective base perm hbase hperm i (e i)).1 (a₁ := xFin) (a₂ := u)
          (Fin.ext (h.trans hu_val.symm))
        exact congrArg Fin.val hinj
      · intro h; rw [h, hu_val]
    rw [hstep1]
    have hstep2 : (r + L * k) % base i ^ e i = u.val ↔
        ((r + L * k : ℕ) : ZMod (base i ^ e i)) = (u.val : ZMod (base i ^ e i)) := by
      rw [ZMod.natCast_eq_natCast_iff', Nat.mod_eq_of_lt u.isLt]
    rw [hstep2]
    have hstep3 : k % base i ^ e i = ciZ.val % base i ^ e i ↔ (k : ZMod (base i ^ e i)) = ciZ := by
      rw [Nat.mod_eq_of_lt ciZ.val_lt, ← ZMod.val_natCast]
      exact ZMod.val_injective (base i ^ e i) |>.eq_iff
    rw [hstep3]
    push_cast
    have hLu : (L : ZMod (base i ^ e i)) * Linv = 1 := by
      simpa [Linv] using Units.mul_inv (ZMod.unitOfCoprime L hcop_pow)
    have hLu' : Linv * (L : ZMod (base i ^ e i)) = 1 := by
      rw [mul_comm]; exact hLu
    constructor
    · intro h
      have h1 : (L : ZMod (base i ^ e i)) * (k : ZMod (base i ^ e i)) =
          (u.val : ZMod (base i ^ e i)) - (r : ZMod (base i ^ e i)) := eq_sub_of_add_eq' h
      calc (k : ZMod (base i ^ e i))
          = (Linv * (L : ZMod (base i ^ e i))) * (k : ZMod (base i ^ e i)) := by rw [hLu', one_mul]
        _ = Linv * ((L : ZMod (base i ^ e i)) * (k : ZMod (base i ^ e i))) := by ring
        _ = ciZ := by rw [h1]
    · intro h
      rw [h]
      change (r : ZMod (base i ^ e i)) + (L : ZMod (base i ^ e i)) *
          (Linv * ((u.val : ZMod (base i ^ e i)) - (r : ZMod (base i ^ e i)))) = _
      rw [← mul_assoc, hLu, one_mul, add_sub_cancel]
  choose ci hci using hex_i
  obtain ⟨c, hc_lt, hc⟩ := finset_crt Finset.univ (fun i => base i ^ e i) ci
    (fun i _ => pow_pos (by have := hbase i; omega) _)
    (fun i _ j _ hij => (hpair i j hij).pow (e i) (e j))
  refine ⟨⟨c, hc_lt⟩, fun k => ?_⟩
  unfold InElementaryBox leaped
  constructor
  · intro hall
    apply (hc k).mp
    intro i _
    exact (hci i k).mp ((halton_in_interval_iff base perm hbase hperm i (e i) (a i) (r + L * k)).mp (hall i))
  · intro hmod i
    have hi := (hc k).mpr hmod i (Finset.mem_univ i)
    exact (halton_in_interval_iff base perm hbase hperm i (e i) (a i) (r + L * k)).mpr ((hci i k).mpr hi)

/-! ## Section 3: Part 1b — Star Discrepancy Upper Bound -/

lemma card_filter_mod_bounds (N M c : ℕ) (hM : 0 < M) (hc : c < M) :
    (N : ℝ) / M - 1 ≤ (((Finset.range N).filter (fun k => k % M = c)).card : ℝ) ∧
      (((Finset.range N).filter (fun k => k % M = c)).card : ℝ) ≤ (N : ℝ) / M + 1 := by
  -- Express N = q * M + rem with rem < M
  set q := N / M
  set rem := N % M
  have hN : N = q * M + rem := by rw [mul_comm]; exact (Nat.div_add_mod N M).symm
  have hrem : rem < M := Nat.mod_lt N hM
  -- The filtered set is {j * M + c | j < q + (if c < rem then 1 else 0)}
  set cnt := q + if c < rem then 1 else 0
  have hcard : ((Finset.range N).filter (fun k => k % M = c)).card = cnt := by
    have heq : (Finset.range N).filter (fun k => k % M = c) =
        (Finset.range cnt).image (fun j => j * M + c) := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_image]
      constructor
      · rintro ⟨hkN, hkmod⟩
        refine ⟨k / M, ?_, ?_⟩
        · have hk_eq : k = (k / M) * M + c := by
            rw [← hkmod, mul_comm]; exact (Nat.div_add_mod k M).symm
          by_cases hcr : c < rem
          · simp only [cnt, if_pos hcr]
            by_contra hge
            push_neg at hge
            have : (q + 1) * M ≤ (k / M) * M := Nat.mul_le_mul_right M hge
            nlinarith
          · simp only [cnt, if_neg hcr]
            by_contra hge
            push_neg at hge
            have : q * M ≤ (k / M) * M := Nat.mul_le_mul_right M hge
            omega
        · rw [← hkmod, mul_comm]; exact Nat.div_add_mod k M
      · rintro ⟨j, hj, rfl⟩
        refine ⟨?_, ?_⟩
        · by_cases hcr : c < rem
          · simp only [cnt, if_pos hcr] at hj
            rcases Nat.lt_or_eq_of_le (Nat.lt_succ_iff.mp hj) with hlt | rfl
            · have : (j + 1) * M ≤ q * M := Nat.mul_le_mul_right M hlt
              nlinarith
            · omega
          · simp only [cnt, if_neg hcr] at hj
            have : (j + 1) * M ≤ q * M := Nat.mul_le_mul_right M hj
            nlinarith
        · rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hc]
    rw [heq, Finset.card_image_of_injective]
    · exact Finset.card_range cnt
    · intro j₁ j₂ h
      have h' : j₁ * M = j₂ * M := Nat.add_right_cancel h
      exact Nat.eq_of_mul_eq_mul_right hM h'
  rw [hcard]
  have hM_pos : (0 : ℝ) < M := by exact_mod_cast hM
  have hN_real : (N : ℝ) = (q : ℝ) * M + (rem : ℝ) := by exact_mod_cast hN
  have hrem_lt : (rem : ℝ) < M := by exact_mod_cast hrem
  have hrem_nn : (0 : ℝ) ≤ rem := Nat.cast_nonneg rem
  have hq_lo : (N : ℝ) / M - 1 ≤ (q : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀ hM_pos]
    nlinarith
  have hq_hi : (q : ℝ) ≤ (N : ℝ) / M := by
    rw [le_div_iff₀ hM_pos]
    nlinarith
  by_cases hcr : c < rem
  · simp only [cnt, if_pos hcr, Nat.cast_add, Nat.cast_one]
    constructor <;> linarith
  · simp only [cnt, if_neg hcr, add_zero]
    constructor <;> linarith

/-- Elementary interval decomposition of `[0, m / b^e)` for `m ≤ b^e` into at most `1 + (b - 1) * e`
pairwise disjoint elementary intervals `(a, e')` with `e' ≤ e`, `a < b ^ e'`. -/
lemma decomp_1d (b e m : ℕ) (hb : 2 ≤ b) (hm : m ≤ b ^ e) :
    ∃ L : List (ℕ × ℕ),
      L.length ≤ 1 + (b - 1) * e ∧
      (∀ p ∈ L, p.1 < b ^ p.2) ∧
      (∀ x : ℝ, (0 ≤ x ∧ x < (m : ℝ) / (b : ℝ) ^ e) ↔
        ∃ p ∈ L, (p.1 : ℝ) / (b : ℝ) ^ p.2 ≤ x ∧ x < ((p.1 : ℝ) + 1) / (b : ℝ) ^ p.2) ∧
      L.Pairwise (fun p q => ∀ x : ℝ,
        ¬ (((p.1 : ℝ) / (b : ℝ) ^ p.2 ≤ x ∧ x < ((p.1 : ℝ) + 1) / (b : ℝ) ^ p.2) ∧
           ((q.1 : ℝ) / (b : ℝ) ^ q.2 ≤ x ∧ x < ((q.1 : ℝ) + 1) / (b : ℝ) ^ q.2))) ∧
      (L.map fun p => (1 : ℝ) / (b : ℝ) ^ p.2).sum = (m : ℝ) / (b : ℝ) ^ e := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  by_cases hmeq : m = b ^ e
  · subst hmeq
    refine ⟨[(0, 0)], by simp, by simp, ?_, by simp, ?_⟩
    · intro x
      have hne : (b : ℝ) ^ e ≠ 0 := pow_ne_zero e (ne_of_gt hb0)
      push_cast
      rw [div_self hne]
      simp
    · have hne : (b : ℝ) ^ e ≠ 0 := pow_ne_zero e (ne_of_gt hb0)
      push_cast
      rw [div_self hne]
      simp
  · have hmlt : m < b ^ e := lt_of_le_of_ne hm hmeq
    -- Stronger induction on e for m < b ^ e: length ≤ (b - 1) * e!
    suffices ∀ e m, m < b ^ e →
        ∃ L : List (ℕ × ℕ),
          L.length ≤ (b - 1) * e ∧
          (∀ p ∈ L, p.1 < b ^ p.2) ∧
          (∀ x : ℝ, (0 ≤ x ∧ x < (m : ℝ) / (b : ℝ) ^ e) ↔
            ∃ p ∈ L, (p.1 : ℝ) / (b : ℝ) ^ p.2 ≤ x ∧ x < ((p.1 : ℝ) + 1) / (b : ℝ) ^ p.2) ∧
          L.Pairwise (fun p q => ∀ x : ℝ,
            ¬ (((p.1 : ℝ) / (b : ℝ) ^ p.2 ≤ x ∧ x < ((p.1 : ℝ) + 1) / (b : ℝ) ^ p.2) ∧
               ((q.1 : ℝ) / (b : ℝ) ^ q.2 ≤ x ∧ x < ((q.1 : ℝ) + 1) / (b : ℝ) ^ q.2))) ∧
          (L.map fun p => (1 : ℝ) / (b : ℝ) ^ p.2).sum = (m : ℝ) / (b : ℝ) ^ e by
      obtain ⟨L, hlen, hlt, hmem, hdisj, hsum⟩ := this e m hmlt
      exact ⟨L, by omega, hlt, hmem, hdisj, hsum⟩
    intro e
    induction e with
    | zero =>
      intro m hm0
      have : m = 0 := by simpa using hm0
      subst this
      refine ⟨[], by simp, by simp, ?_, by simp, by simp⟩
      intro x; simp
    | succ e ih =>
      intro m hm_lt
      set q := m / b
      set r := m % b
      have hq_lt : q < b ^ e := by
        rw [Nat.div_lt_iff_lt_mul (by omega : 0 < b), ← pow_succ]
        exact hm_lt
      have hr_lt : r < b := Nat.mod_lt m (by omega)
      have hm_eq : m = q * b + r := by rw [mul_comm]; exact (Nat.div_add_mod m b).symm
      obtain ⟨L0, hlen0, hlt0, hmem0, hdisj0, hsum0⟩ := ih q hq_lt
      let Lr : List (ℕ × ℕ) := (List.range r).map (fun j => (q * b + j, e + 1))
      refine ⟨L0 ++ Lr, ?_, ?_, ?_, ?_, ?_⟩
      · rw [List.length_append, List.length_map, List.length_range]
        have : r ≤ b - 1 := by omega
        calc L0.length + r ≤ (b - 1) * e + (b - 1) := by omega
          _ = (b - 1) * (e + 1) := by ring
      · intro p hp
        rw [List.mem_append] at hp
        rcases hp with hp0 | hpr
        · exact hlt0 p hp0
        · rw [List.mem_map] at hpr
          rcases hpr with ⟨j, hj, rfl⟩
          rw [List.mem_range] at hj
          dsimp only
          have : (q + 1) * b ≤ b ^ e * b := Nat.mul_le_mul_right b hq_lt
          rw [pow_succ]; nlinarith
      · intro x
        have hqb_eq : (q : ℝ) / (b : ℝ) ^ e = ((q * b : ℕ) : ℝ) / (b : ℝ) ^ (e + 1) := by
          push_cast; rw [pow_succ, mul_div_mul_right _ _ (ne_of_gt hb0)]
        have hLr_mem :
            (∃ p ∈ Lr, (p.1 : ℝ) / (b : ℝ) ^ p.2 ≤ x ∧ x < ((p.1 : ℝ) + 1) / (b : ℝ) ^ p.2) ↔
              ((q * b : ℕ) : ℝ) / (b : ℝ) ^ (e + 1) ≤ x ∧ x < (m : ℝ) / (b : ℝ) ^ (e + 1) := by
          have hbpow : (0 : ℝ) < (b : ℝ) ^ (e + 1) := pow_pos hb0 _
          constructor
          · rintro ⟨p, hp, h1, h2⟩
            rw [List.mem_map] at hp
            rcases hp with ⟨j, hj, rfl⟩
            rw [List.mem_range] at hj
            dsimp only at h1 h2
            constructor
            · refine le_trans ?_ h1
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hbpow)
              exact_mod_cast Nat.le_add_right (q * b) j
            · refine lt_of_lt_of_le h2 ?_
              refine div_le_div_of_nonneg_right ?_ (le_of_lt hbpow)
              have : q * b + j + 1 ≤ m := by omega
              exact_mod_cast this
          · rintro ⟨h1, h2⟩
            have hx_lo : ((q * b : ℕ) : ℝ) ≤ x * (b : ℝ) ^ (e + 1) := (div_le_iff₀ hbpow).mp h1
            have hx_hi : x * (b : ℝ) ^ (e + 1) < (m : ℝ) := (lt_div_iff₀ hbpow).mp h2
            set t := Nat.floor (x * (b : ℝ) ^ (e + 1))
            have ht_ge : q * b ≤ t := Nat.le_floor hx_lo
            have ht_lt : t < m := (Nat.floor_lt (by linarith [Nat.cast_nonneg (α := ℝ) (q * b)])).mpr hx_hi
            refine ⟨(q * b + (t - q * b), e + 1), ?_, ?_, ?_⟩
            · rw [List.mem_map]
              exact ⟨t - q * b, List.mem_range.mpr (by omega), rfl⟩
            · dsimp only
              rw [show q * b + (t - q * b) = t by omega, div_le_iff₀ hbpow]
              exact Nat.floor_le (by linarith [Nat.cast_nonneg (α := ℝ) (q * b)])
            · dsimp only
              rw [show q * b + (t - q * b) = t by omega, lt_div_iff₀ hbpow]
              exact Nat.lt_floor_add_one _
        constructor
        · rintro ⟨hx0, hxm⟩
          by_cases hxq : x < (q : ℝ) / (b : ℝ) ^ e
          · obtain ⟨p, hp, hpx⟩ := (hmem0 x).mp ⟨hx0, hxq⟩
            exact ⟨p, List.mem_append_left _ hp, hpx⟩
          · push_neg at hxq
            rw [hqb_eq] at hxq
            obtain ⟨p, hp, hpx⟩ := hLr_mem.mpr ⟨hxq, hxm⟩
            exact ⟨p, List.mem_append_right _ hp, hpx⟩
        · rintro ⟨p, hp, hpx⟩
          rw [List.mem_append] at hp
          rcases hp with hp0 | hpr
          · have ⟨hx0, hxq⟩ := (hmem0 x).mpr ⟨p, hp0, hpx⟩
            refine ⟨hx0, lt_of_lt_of_le hxq ?_⟩
            rw [hqb_eq]
            refine div_le_div_of_nonneg_right ?_ (le_of_lt (pow_pos hb0 _))
            exact_mod_cast (show q * b ≤ m by omega)
          · have ⟨hxq, hxm⟩ := hLr_mem.mp ⟨p, hpr, hpx⟩
            exact ⟨le_trans (by positivity) hxq, hxm⟩
      · rw [List.pairwise_append]
        refine ⟨hdisj0, ?_, ?_⟩
        · rw [List.pairwise_map]
          refine List.pairwise_lt_range.imp ?_
          intro j₁ j₂ hlt x ⟨⟨_, h1hi⟩, ⟨h2lo, _⟩⟩
          have hbpow : (0 : ℝ) < (b : ℝ) ^ (e + 1) := pow_pos hb0 _
          have h1 : x * (b : ℝ) ^ (e + 1) < ((q * b + j₁ : ℕ) : ℝ) + 1 := (lt_div_iff₀ hbpow).mp h1hi
          have h2 : ((q * b + j₂ : ℕ) : ℝ) ≤ x * (b : ℝ) ^ (e + 1) := (div_le_iff₀ hbpow).mp h2lo
          have h3 : ((q * b + j₁ + 1 : ℕ) : ℝ) ≤ ((q * b + j₂ : ℕ) : ℝ) := by
            exact_mod_cast (show q * b + j₁ + 1 ≤ q * b + j₂ by omega)
          push_cast at h1 h2 h3; linarith
        · intro p hp0 p' hpr x ⟨hpx, hp'x⟩
          have hxq := ((hmem0 x).mpr ⟨p, hp0, hpx⟩).2
          rw [List.mem_map] at hpr
          rcases hpr with ⟨j, _, rfl⟩
          dsimp only at hp'x
          have hqb_eq : (q : ℝ) / (b : ℝ) ^ e = ((q * b : ℕ) : ℝ) / (b : ℝ) ^ (e + 1) := by
            push_cast; rw [pow_succ, mul_div_mul_right _ _ (ne_of_gt hb0)]
          have hge : ((q * b : ℕ) : ℝ) / (b : ℝ) ^ (e + 1) ≤ x := by
            refine le_trans ?_ hp'x.1
            refine div_le_div_of_nonneg_right ?_ (le_of_lt (pow_pos hb0 _))
            exact_mod_cast Nat.le_add_right (q * b) j
          linarith
      · rw [List.map_append, List.sum_append, hsum0]
        have hLr_sum : (Lr.map fun p => (1 : ℝ) / (b : ℝ) ^ p.2).sum = (r : ℝ) / (b : ℝ) ^ (e + 1) := by
          simp only [Lr, List.map_map, Function.comp_def, List.map_const', List.length_range,
                     List.sum_replicate, nsmul_eq_mul, mul_one_div]
        rw [hLr_sum, show (q : ℝ) / (b : ℝ) ^ e = ((q * b : ℕ) : ℝ) / (b : ℝ) ^ (e + 1) by
          push_cast; rw [pow_succ, mul_div_mul_right _ _ (ne_of_gt hb0)]]
        rw [← add_div, hm_eq]
        push_cast; rfl

lemma prod_sub_prod_le {d : ℕ} (u v : Fin d → ℝ)
    (hu0 : ∀ i, 0 ≤ u i) (hu1 : ∀ i, u i ≤ 1)
    (hv0 : ∀ i, 0 ≤ v i) (hv1 : ∀ i, v i ≤ 1)
    (huv : ∀ i, u i ≤ v i) :
    (∏ i, v i) - (∏ i, u i) ≤ ∑ i, (v i - u i) := by
  suffices ∀ s : Finset (Fin d), (∏ i ∈ s, v i) - (∏ i ∈ s, u i) ≤ ∑ i ∈ s, (v i - u i) by
    exact this Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, Finset.sum_insert ha]
    have hps_u : 0 ≤ ∏ i ∈ s, u i := Finset.prod_nonneg fun i _ => hu0 i
    have hps_u1 : ∏ i ∈ s, u i ≤ 1 := Finset.prod_le_one (fun i _ => hu0 i) (fun i _ => hu1 i)
    have hps_v : 0 ≤ ∏ i ∈ s, v i := Finset.prod_nonneg fun i _ => hv0 i
    have hps_v1 : ∏ i ∈ s, v i ≤ 1 := Finset.prod_le_one (fun i _ => hv0 i) (fun i _ => hv1 i)
    have hvu : 0 ≤ v a - u a := sub_nonneg.mpr (huv a)
    have hdiff_nn : 0 ≤ (∏ i ∈ s, v i) - (∏ i ∈ s, u i) :=
      sub_nonneg.mpr (Finset.prod_le_prod (fun i _ => hu0 i) (fun i _ => huv i))
    have h1 : v a * (∏ i ∈ s, v i) - u a * (∏ i ∈ s, u i) =
        (v a - u a) * (∏ i ∈ s, v i) + u a * ((∏ i ∈ s, v i) - (∏ i ∈ s, u i)) := by ring
    rw [h1]
    have h2 : (v a - u a) * (∏ i ∈ s, v i) ≤ v a - u a := by nlinarith
    have hua0 : 0 ≤ u a := hu0 a
    have hua1 : u a ≤ 1 := hu1 a
    have h3 : u a * ((∏ i ∈ s, v i) - (∏ i ∈ s, u i)) ≤ (∏ i ∈ s, v i) - (∏ i ∈ s, u i) := by nlinarith
    linarith

/-- Count points in a Cartesian product of disjoint 1D elementary-interval lists. -/
lemma product_box_discrepancy {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (r L N : ℕ) (hbase : ∀ i, 2 ≤ base i)
    (hpair : ∀ i j, i ≠ j → Nat.Coprime (base i) (base j))
    (hperm : ValidDigitMaps base perm)
    (hLcop : ∀ i, Nat.Coprime (base i) L)
    (hN : 0 < N)
    (Ls : ∀ i : Fin d, List (ℕ × ℕ))
    (hLt : ∀ i, ∀ p ∈ Ls i, p.1 < base i ^ p.2)
    (hDisj : ∀ i, (Ls i).Pairwise (fun p q => ∀ x : ℝ,
      ¬ (((p.1 : ℝ) / (base i : ℝ) ^ p.2 ≤ x ∧ x < ((p.1 : ℝ) + 1) / (base i : ℝ) ^ p.2) ∧
         ((q.1 : ℝ) / (base i : ℝ) ^ q.2 ≤ x ∧ x < ((q.1 : ℝ) + 1) / (base i : ℝ) ^ q.2))))
    (u : Fin d → ℝ)
    (hMem : ∀ i (x : ℝ), (0 ≤ x ∧ x < u i) ↔
      ∃ p ∈ Ls i, (p.1 : ℝ) / (base i : ℝ) ^ p.2 ≤ x ∧ x < ((p.1 : ℝ) + 1) / (base i : ℝ) ^ p.2)
    (hVol : ∀ i, ((Ls i).map fun p => (1 : ℝ) / (base i : ℝ) ^ p.2).sum = u i) :
    |(boxCount (leaped base perm r L) N u : ℝ) / N - ∏ i, u i| ≤
      (∏ i, ((Ls i).length : ℝ)) / N := by
  classical
  -- Index set of elementary boxes in the Cartesian product: Π i : Fin d, Fin (Ls i).length
  let Boxes := ∀ i : Fin d, Fin (Ls i).length
  let boxA (B : Boxes) (i : Fin d) : ℕ := ((Ls i).get (B i)).1
  let boxE (B : Boxes) (i : Fin d) : ℕ := ((Ls i).get (B i)).2
  let boxSet (B : Boxes) : Finset ℕ :=
    (Finset.range N).filter (fun k => InElementaryBox base (boxA B) (boxE B) (leaped base perm r L k))
  -- The filtered set for boxCount is the disjoint biUnion of boxSet B over all B : Boxes
  have hcover :
      (Finset.range N).filter (fun k => ∀ i, leaped base perm r L k i < u i) =
        Finset.univ.biUnion boxSet := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and, boxSet]
    constructor
    · rintro ⟨hkN, hku⟩
      have hex : ∀ i, ∃ idx : Fin (Ls i).length,
          ((Ls i).get idx).1 / (base i : ℝ) ^ ((Ls i).get idx).2 ≤ leaped base perm r L k i ∧
          leaped base perm r L k i < (((Ls i).get idx).1 + 1) / (base i : ℝ) ^ ((Ls i).get idx).2 := by
        intro i
        obtain ⟨p, hp, hpx⟩ := (hMem i (leaped base perm r L k i)).mp
          ⟨halton_nonneg base perm (r + L * k) i, hku i⟩
        obtain ⟨idx, rfl⟩ := List.mem_iff_get.mp hp
        exact ⟨idx, hpx⟩
      choose B hB using hex
      exact ⟨B, hkN, hB⟩
    · rintro ⟨B, hkN, hB⟩
      refine ⟨hkN, fun i => ?_⟩
      exact ((hMem i (leaped base perm r L k i)).mpr ⟨(Ls i).get (B i), List.get_mem _ _, hB i⟩).2
  have hdisj_boxes : Set.PairwiseDisjoint (Finset.univ : Finset Boxes) boxSet := by
    intro B₁ _ B₂ _ hne
    change Disjoint (boxSet B₁) (boxSet B₂)
    rw [Finset.disjoint_left]
    intro k hk1 hk2
    simp only [boxSet, Finset.mem_filter] at hk1 hk2
    have hex : ∃ i, B₁ i ≠ B₂ i := by
      by_contra hall; push_neg at hall; exact hne (funext hall)
    obtain ⟨i, hi⟩ := hex
    have hp := List.pairwise_iff_get.mp (hDisj i)
    rcases lt_or_gt_of_ne hi with hlt | hgt
    · exact hp (B₁ i) (B₂ i) hlt (leaped base perm r L k i) ⟨hk1.2 i, hk2.2 i⟩
    · exact hp (B₂ i) (B₁ i) hgt (leaped base perm r L k i) ⟨hk2.2 i, hk1.2 i⟩
  have hcard_eq : (boxCount (leaped base perm r L) N u : ℝ) = ∑ B : Boxes, ((boxSet B).card : ℝ) := by
    unfold boxCount
    rw [hcover, Finset.card_biUnion hdisj_boxes]
    push_cast; rfl
  -- Volume identity: ∏ i, u i = ∑ B : Boxes, 1 / ∏ i, b_i^(boxE B i)
  have hvol_eq : ∏ i, u i = ∑ B : Boxes, (1 : ℝ) / ((∏ i, base i ^ boxE B i : ℕ) : ℝ) := by
    have hlist_sum : ∀ (L : List (ℕ × ℕ)) (f : ℕ × ℕ → ℝ),
        (L.map f).sum = ∑ idx : Fin L.length, f (L.get idx) := by
      intro L f
      induction L with
      | nil => simp
      | cons hd tl ih =>
        rw [List.map_cons, List.sum_cons, ih]
        symm
        simpa [List.length_cons] using Fin.sum_univ_succ (fun idx : Fin (tl.length + 1) => f ((hd :: tl).get idx))
    have h1 : ∀ i, u i = ∑ idx : Fin (Ls i).length, (1 : ℝ) / (base i : ℝ) ^ ((Ls i).get idx).2 := by
      intro i
      rw [← hVol i, hlist_sum]
    rw [Finset.prod_congr rfl fun i _ => h1 i, Fintype.prod_sum]
    refine Finset.sum_congr rfl fun B _ => ?_
    push_cast
    rw [Finset.prod_div_distrib, Finset.prod_const_one]
  -- Bound each box's discrepancy by 1 / N
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hbox_err : ∀ B : Boxes,
      |((boxSet B).card : ℝ) / N - (1 : ℝ) / ((∏ i, base i ^ boxE B i : ℕ) : ℝ)| ≤ 1 / (N : ℝ) := by
    intro B
    set M := ∏ i, base i ^ boxE B i
    have hM_pos : 0 < M := Finset.prod_pos fun i _ => pow_pos (by have := hbase i; omega) _
    obtain ⟨c, hc⟩ := leaped_inElementaryBox_iff base perm r L hbase hpair hperm hLcop
      (boxA B) (boxE B) (fun i => hLt i _ (List.get_mem _ _))
    have hset : boxSet B = (Finset.range N).filter (fun k => k % M = c.val) := by
      ext k; simp only [boxSet, Finset.mem_filter, hc, M]
    rw [hset]
    obtain ⟨hlo, hhi⟩ := card_filter_mod_bounds N M c.val hM_pos c.isLt
    have hM_real : (0 : ℝ) < M := by exact_mod_cast hM_pos
    rw [abs_le]
    constructor
    · rw [le_sub_iff_add_le, le_div_iff₀ hN_pos]
      have : ((N : ℝ) / M - 1) = (-(1 / (N : ℝ)) + 1 / M) * N := by
        field_simp [ne_of_gt hN_pos, ne_of_gt hM_real]; ring
      linarith
    · rw [sub_le_iff_le_add, div_le_iff₀ hN_pos]
      have : ((N : ℝ) / M + 1) = (1 / (N : ℝ) + 1 / M) * N := by
        field_simp [ne_of_gt hN_pos, ne_of_gt hM_real]; ring
      linarith
  rw [hcard_eq, hvol_eq, Finset.sum_div, ← Finset.sum_sub_distrib]
  calc |∑ B : Boxes, (((boxSet B).card : ℝ) / N - 1 / ((∏ i, base i ^ boxE B i : ℕ) : ℝ))|
      ≤ ∑ B : Boxes, |((boxSet B).card : ℝ) / N - 1 / ((∏ i, base i ^ boxE B i : ℕ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _B : Boxes, (1 / (N : ℝ)) := Finset.sum_le_sum fun B _ => hbox_err B
    _ = (Fintype.card Boxes : ℝ) / N := by simp [div_eq_mul_inv]
    _ = (∏ i, ((Ls i).length : ℝ)) / N := by
        congr 1
        simp only [Boxes, Fintype.card_pi, Fintype.card_fin]
        push_cast; rfl

lemma starDiscrepancy_le_of_coprime {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (r L N : ℕ) (e : Fin d → ℕ)
    (hbase : ∀ i, 2 ≤ base i)
    (hpair : ∀ i j, i ≠ j → Nat.Coprime (base i) (base j))
    (hperm : ValidDigitMaps base perm)
    (hLcop : ∀ i, Nat.Coprime (base i) L)
    (hN : 0 < N) :
    starDiscrepancy (leaped base perm r L) N ≤
      (∏ i, (1 + ((base i : ℝ) - 1) * e i)) / N + ∑ i, 1 / (base i : ℝ) ^ e i := by
  unfold starDiscrepancy
  have hne : ({δ : ℝ | ∃ t : Fin d → ℝ, (∀ i, t i ∈ Set.Icc 0 1) ∧
      δ = |(boxCount (leaped base perm r L) N t : ℝ) / N - ∏ i, t i|}).Nonempty :=
    ⟨|(boxCount (leaped base perm r L) N (fun _ => 0) : ℝ) / N - ∏ _i : Fin d, (0 : ℝ)|,
      fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  refine csSup_le hne ?_
  rintro δ ⟨t, ht, rfl⟩
  -- For each i, define lower and upper integer grid points mLo i ≤ t i * b_i^{e_i} ≤ mHi i
  let mLo (i : Fin d) : ℕ := Nat.floor (t i * (base i : ℝ) ^ e i)
  let mHi (i : Fin d) : ℕ := min (mLo i + 1) (base i ^ e i)
  have hb_pos : ∀ i, (0 : ℝ) < (base i : ℝ) ^ e i := fun i => by
    have := hbase i
    have : (0 : ℝ) < (base i : ℝ) := by exact_mod_cast (show 0 < base i by omega)
    positivity
  have hmLo_le : ∀ i, mLo i ≤ base i ^ e i := by
    intro i
    have h1 : t i * (base i : ℝ) ^ e i ≤ ((base i ^ e i : ℕ) : ℝ) := by
      push_cast; nlinarith [(ht i).2, hb_pos i]
    exact Nat.floor_le_of_le h1
  have hmHi_le : ∀ i, mHi i ≤ base i ^ e i := fun i => min_le_right _ _
  let uLo (i : Fin d) : ℝ := (mLo i : ℝ) / (base i : ℝ) ^ e i
  let uHi (i : Fin d) : ℝ := (mHi i : ℝ) / (base i : ℝ) ^ e i
  have huLo_le_t : ∀ i, uLo i ≤ t i := by
    intro i
    rw [div_le_iff₀ (hb_pos i)]
    exact Nat.floor_le (mul_nonneg (ht i).1 (le_of_lt (hb_pos i)))
  have ht_le_uHi : ∀ i, t i ≤ uHi i := by
    intro i
    by_cases h1 : mLo i + 1 ≤ base i ^ e i
    · simp only [uHi, mHi, min_eq_left h1]
      rw [le_div_iff₀ (hb_pos i)]
      exact le_of_lt (by simpa [Nat.cast_add, Nat.cast_one] using Nat.lt_floor_add_one (t i * (base i : ℝ) ^ e i))
    · simp only [uHi, mHi, min_eq_right (le_of_not_ge h1)]
      push_cast
      rw [div_self (ne_of_gt (hb_pos i))]
      exact (ht i).2
  have huLo_gap : ∀ i, t i - uLo i ≤ 1 / (base i : ℝ) ^ e i := by
    intro i
    have hlt := Nat.lt_floor_add_one (t i * (base i : ℝ) ^ e i)
    have h1 : t i * (base i : ℝ) ^ e i - (mLo i : ℝ) ≤ 1 := by linarith
    calc t i - uLo i = (t i * (base i : ℝ) ^ e i - (mLo i : ℝ)) / (base i : ℝ) ^ e i := by
          dsimp only [uLo]; field_simp [ne_of_gt (hb_pos i)]
      _ ≤ 1 / (base i : ℝ) ^ e i := div_le_div_of_nonneg_right h1 (le_of_lt (hb_pos i))
  have huHi_gap : ∀ i, uHi i - t i ≤ 1 / (base i : ℝ) ^ e i := by
    intro i
    have hmHi_le1 : (mHi i : ℝ) ≤ (mLo i : ℝ) + 1 := by
      exact_mod_cast min_le_left (mLo i + 1) (base i ^ e i)
    have hle : (mLo i : ℝ) ≤ t i * (base i : ℝ) ^ e i :=
      Nat.floor_le (mul_nonneg (ht i).1 (le_of_lt (hb_pos i)))
    calc uHi i - t i = ((mHi i : ℝ) - t i * (base i : ℝ) ^ e i) / (base i : ℝ) ^ e i := by
          dsimp only [uHi]; field_simp [ne_of_gt (hb_pos i)]
      _ ≤ 1 / (base i : ℝ) ^ e i := div_le_div_of_nonneg_right (by linarith) (le_of_lt (hb_pos i))
  -- Decompose uLo and uHi
  have hdecLo : ∀ i, ∃ L : List (ℕ × ℕ), _ := fun i => decomp_1d (base i) (e i) (mLo i) (hbase i) (hmLo_le i)
  have hdecHi : ∀ i, ∃ L : List (ℕ × ℕ), _ := fun i => decomp_1d (base i) (e i) (mHi i) (hbase i) (hmHi_le i)
  choose LLo hLLo_len hLLo_lt hLLo_mem hLLo_disj hLLo_sum using hdecLo
  choose LHi hLHi_len hLHi_lt hLHi_mem hLHi_disj hLHi_sum using hdecHi
  have herrLo := product_box_discrepancy base perm r L N hbase hpair hperm hLcop hN
    LLo hLLo_lt hLLo_disj uLo hLLo_mem hLLo_sum
  have herrHi := product_box_discrepancy base perm r L N hbase hpair hperm hLcop hN
    LHi hLHi_lt hLHi_disj uHi hLHi_mem hLHi_sum
  have hcnt_lo : (boxCount (leaped base perm r L) N uLo : ℝ) ≤ (boxCount (leaped base perm r L) N t : ℝ) := by
    unfold boxCount
    exact_mod_cast Finset.card_le_card (fun k hk => by
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, fun i => lt_of_lt_of_le (hk.2 i) (huLo_le_t i)⟩)
  have hcnt_hi : (boxCount (leaped base perm r L) N t : ℝ) ≤ (boxCount (leaped base perm r L) N uHi : ℝ) := by
    unfold boxCount
    exact_mod_cast Finset.card_le_card (fun k hk => by
      simp only [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, fun i => lt_of_lt_of_le (hk.2 i) (ht_le_uHi i)⟩)
  have hKLo : (∏ i, ((LLo i).length : ℝ)) ≤ ∏ i, (1 + ((base i : ℝ) - 1) * e i) := by
    refine Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
    have h := hLLo_len i
    have hb1 : 1 ≤ base i := by have := hbase i; omega
    have hcast : ((LLo i).length : ℝ) ≤ ((1 + (base i - 1) * e i : ℕ) : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hb1, Nat.cast_one] at hcast
  have hKHi : (∏ i, ((LHi i).length : ℝ)) ≤ ∏ i, (1 + ((base i : ℝ) - 1) * e i) := by
    refine Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) fun i _ => ?_
    have h := hLHi_len i
    have hb1 : 1 ≤ base i := by have := hbase i; omega
    have hcast : ((LHi i).length : ℝ) ≤ ((1 + (base i - 1) * e i : ℕ) : ℝ) := by exact_mod_cast h
    rwa [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_sub hb1, Nat.cast_one] at hcast
  have hN_pos : (0 : ℝ) < N := by exact_mod_cast hN
  have hvol_lo : (∏ i, t i) - (∏ i, uLo i) ≤ ∑ i, 1 / (base i : ℝ) ^ e i := by
    calc (∏ i, t i) - (∏ i, uLo i)
        ≤ ∑ i, (t i - uLo i) := prod_sub_prod_le uLo t
            (fun i => by positivity) (fun i => le_trans (huLo_le_t i) (ht i).2)
            (fun i => (ht i).1) (fun i => (ht i).2) huLo_le_t
      _ ≤ ∑ i, 1 / (base i : ℝ) ^ e i := Finset.sum_le_sum fun i _ => huLo_gap i
  have hvol_hi : (∏ i, uHi i) - (∏ i, t i) ≤ ∑ i, 1 / (base i : ℝ) ^ e i := by
    calc (∏ i, uHi i) - (∏ i, t i)
        ≤ ∑ i, (uHi i - t i) := prod_sub_prod_le t uHi
            (fun i => (ht i).1) (fun i => (ht i).2)
            (fun i => by positivity) (fun i => by
              rw [div_le_one (hb_pos i)]; exact_mod_cast hmHi_le i)
            ht_le_uHi
      _ ≤ ∑ i, 1 / (base i : ℝ) ^ e i := Finset.sum_le_sum fun i _ => huHi_gap i
  rw [abs_le]
  constructor
  · have h1 := (abs_le.mp herrLo).1
    have h2 : (boxCount (leaped base perm r L) N uLo : ℝ) / N ≤
        (boxCount (leaped base perm r L) N t : ℝ) / N :=
      div_le_div_of_nonneg_right hcnt_lo (le_of_lt hN_pos)
    have h3 : (∏ i, ((LLo i).length : ℝ)) / N ≤ (∏ i, (1 + ((base i : ℝ) - 1) * e i)) / N :=
      div_le_div_of_nonneg_right hKLo (le_of_lt hN_pos)
    linarith
  · have h1 := (abs_le.mp herrHi).2
    have h2 : (boxCount (leaped base perm r L) N t : ℝ) / N ≤
        (boxCount (leaped base perm r L) N uHi : ℝ) / N :=
      div_le_div_of_nonneg_right hcnt_hi (le_of_lt hN_pos)
    have h3 : (∏ i, ((LHi i).length : ℝ)) / N ≤ (∏ i, (1 + ((base i : ℝ) - 1) * e i)) / N :=
      div_le_div_of_nonneg_right hKHi (le_of_lt hN_pos)
    linarith

/-! ## Section 4: Parts 1c and 1d — Non-Coprime Lower Bound and Tendsto Equivalence -/

lemma starDiscrepancy_bddAbove {d : ℕ} (x : ℕ → Fin d → ℝ) (N : ℕ) :
    BddAbove {δ : ℝ | ∃ t : Fin d → ℝ, (∀ i, t i ∈ Set.Icc 0 1) ∧
      δ = |(boxCount x N t : ℝ) / N - ∏ i, t i|} := by
  refine ⟨2, ?_⟩
  rintro δ ⟨t, ht, rfl⟩
  have h1 : (0 : ℝ) ≤ (boxCount x N t : ℝ) / N := by positivity
  have h2 : (boxCount x N t : ℝ) / N ≤ 1 := by
    by_cases hN : N = 0
    · subst hN; simp
    · rw [div_le_one (by exact_mod_cast Nat.pos_of_ne_zero hN)]
      have hle : boxCount x N t ≤ N := by
        unfold boxCount
        exact (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast hle
  have h3 : (0 : ℝ) ≤ ∏ i, t i := Finset.prod_nonneg fun i _ => (ht i).1
  have h4 : ∏ i, t i ≤ 1 := Finset.prod_le_one (fun i _ => (ht i).1) (fun i _ => (ht i).2)
  rw [abs_le]
  constructor <;> linarith

lemma starDiscrepancy_nonneg {d : ℕ} (x : ℕ → Fin d → ℝ) (N : ℕ) :
    0 ≤ starDiscrepancy x N := by
  unfold starDiscrepancy
  have hmem : |(boxCount x N (fun _ => 0) : ℝ) / N - ∏ _i : Fin d, (0 : ℝ)| ∈
      {δ : ℝ | ∃ t : Fin d → ℝ, (∀ i, t i ∈ Set.Icc 0 1) ∧
        δ = |(boxCount x N t : ℝ) / N - ∏ i, t i|} :=
    ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, rfl⟩
  exact le_trans (abs_nonneg _) (le_csSup (starDiscrepancy_bddAbove x N) hmem)

lemma starDiscrepancy_ge_of_not_coprime {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (r L N : ℕ) (i : Fin d)
    (hbase : ∀ j, 2 ≤ base j) (hperm : ValidDigitMaps base perm)
    (hnot : ¬ Nat.Coprime (base i) L) (hN : 0 < N) :
    1 / (2 * (base i : ℝ)) ≤ starDiscrepancy (leaped base perm r L) N := by
  set g := Nat.gcd (base i) L
  have hg_ne1 : g ≠ 1 := hnot
  have hg_dvd_b : g ∣ base i := Nat.gcd_dvd_left _ _
  have hg_dvd_L : g ∣ L := Nat.gcd_dvd_right _ _
  have hb_pos : 0 < base i := by have := hbase i; omega
  have hg_pos : 0 < g := Nat.pos_of_dvd_of_pos hg_dvd_b hb_pos
  have hg_ge2 : 2 ≤ g := by omega
  have hg_le_b : g ≤ base i := Nat.le_of_dvd hb_pos hg_dvd_b
  -- Pick u₀ < g ≤ base i with u₀ ≠ r % g
  let u₀ : ℕ := (r % g + 1) % g
  have hu₀_lt_g : u₀ < g := Nat.mod_lt _ hg_pos
  have hu₀_lt_b : u₀ < base i := lt_of_lt_of_le hu₀_lt_g hg_le_b
  have hu₀_ne : u₀ ≠ r % g := by
    have hrm : r % g < g := Nat.mod_lt r hg_pos
    by_cases h : r % g + 1 < g
    · simp only [u₀, Nat.mod_eq_of_lt h]; omega
    · have : r % g + 1 = g := by omega
      simp only [u₀, this, Nat.mod_self]; omega
  -- For every k, (r + L * k) % base i ≠ u₀
  have hmiss_u : ∀ k : ℕ, (r + L * k) % base i ≠ u₀ := by
    intro k heq
    have h1 := congrArg (· % g) heq
    rw [Nat.mod_mod_of_dvd _ hg_dvd_b, Nat.mod_eq_of_lt hu₀_lt_g] at h1
    have h2 : (r + L * k) % g = r % g := by
      rw [Nat.add_mod, Nat.mul_mod, Nat.mod_eq_zero_of_dvd hg_dvd_L, zero_mul, Nat.zero_mod, add_zero, Nat.mod_mod]
    exact hu₀_ne (h1.symm.trans h2)
  -- Let d₀ = perm i 0 u₀ < base i; then no point has i-th coord in [d₀ / b_i, (d₀ + 1) / b_i)
  let d₀ : ℕ := perm i 0 u₀
  have hd₀_lt : d₀ < base i := perm_lt_base base perm hbase hperm i 0 u₀ hu₀_lt_b
  have hmiss_d : ∀ k : ℕ,
      ¬ ((d₀ : ℝ) / (base i : ℝ) ≤ leaped base perm r L k i ∧
         leaped base perm r L k i < ((d₀ : ℝ) + 1) / (base i : ℝ)) := by
    intro k hk
    have hk' : (d₀ : ℝ) / (base i : ℝ) ^ 1 ≤ halton base perm (r + L * k) i ∧
        halton base perm (r + L * k) i < ((d₀ : ℝ) + 1) / (base i : ℝ) ^ 1 := by
      simpa [leaped] using hk
    have hpf := (halton_in_interval_iff base perm hbase hperm i 1 d₀ (r + L * k)).mp hk'
    simp only [prefixVal, Finset.range_one, Finset.sum_singleton, pow_zero, Nat.div_one,
               Nat.sub_self, mul_one] at hpf
    have hinj := (hperm i 0).2.injOn
      (Set.mem_Iio.mpr (Nat.mod_lt _ hb_pos))
      (Set.mem_Iio.mpr hu₀_lt_b) hpf
    exact hmiss_u k hinj
  -- Define t₁, t₂ ∈ [0, 1]^d
  classical
  let t₁ : Fin d → ℝ := fun j => if j = i then (d₀ : ℝ) / (base i : ℝ) else 1
  let t₂ : Fin d → ℝ := fun j => if j = i then ((d₀ : ℝ) + 1) / (base i : ℝ) else 1
  have hb_rpos : (0 : ℝ) < (base i : ℝ) := by exact_mod_cast hb_pos
  have ht₁ : ∀ j, t₁ j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j; simp only [t₁]
    split_ifs
    · exact ⟨by positivity, (div_le_one hb_rpos).mpr (by exact_mod_cast le_of_lt hd₀_lt)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have ht₂ : ∀ j, t₂ j ∈ Set.Icc (0 : ℝ) 1 := by
    intro j; simp only [t₂]
    split_ifs
    · exact ⟨by positivity, (div_le_one hb_rpos).mpr (by exact_mod_cast hd₀_lt)⟩
    · exact ⟨zero_le_one, le_rfl⟩
  have hcnt_eq : boxCount (leaped base perm r L) N t₁ = boxCount (leaped base perm r L) N t₂ := by
    unfold boxCount
    congr 1
    ext k
    simp only [Finset.mem_filter]
    refine and_congr_right fun _ => ?_
    constructor
    · intro h j
      refine lt_of_lt_of_le (h j) ?_
      simp only [t₁, t₂]
      split_ifs
      · refine div_le_div_of_nonneg_right (by linarith) (le_of_lt hb_rpos)
      · exact le_rfl
    · intro h j
      by_cases hji : j = i
      · subst hji
        have hlt2 : leaped base perm r L k j < ((d₀ : ℝ) + 1) / (base j : ℝ) := by
          simpa [t₂] using h j
        by_contra hge
        simp only [t₁, if_pos rfl, not_lt] at hge
        exact hmiss_d k ⟨hge, hlt2⟩
      · simpa [t₁, t₂, if_neg hji] using h j
  have hprod₁ : ∏ j, t₁ j = (d₀ : ℝ) / (base i : ℝ) := by
    simp [t₁]
  have hprod₂ : ∏ j, t₂ j = ((d₀ : ℝ) + 1) / (base i : ℝ) := by
    simp [t₂]
  have hle1 : |(boxCount (leaped base perm r L) N t₁ : ℝ) / N - ∏ j, t₁ j| ≤
      starDiscrepancy (leaped base perm r L) N :=
    le_csSup (starDiscrepancy_bddAbove _ _) ⟨t₁, ht₁, rfl⟩
  have hle2 : |(boxCount (leaped base perm r L) N t₂ : ℝ) / N - ∏ j, t₂ j| ≤
      starDiscrepancy (leaped base perm r L) N :=
    le_csSup (starDiscrepancy_bddAbove _ _) ⟨t₂, ht₂, rfl⟩
  have hdiff : 1 / (base i : ℝ) ≤
      |(boxCount (leaped base perm r L) N t₁ : ℝ) / N - ∏ j, t₁ j| +
      |(boxCount (leaped base perm r L) N t₂ : ℝ) / N - ∏ j, t₂ j| := by
    rw [hcnt_eq, hprod₁, hprod₂]
    set c := (boxCount (leaped base perm r L) N t₂ : ℝ) / N
    have htri := abs_sub (c - (d₀ : ℝ) / (base i : ℝ)) (c - ((d₀ : ℝ) + 1) / (base i : ℝ))
    have hsub : (c - (d₀ : ℝ) / (base i : ℝ)) - (c - ((d₀ : ℝ) + 1) / (base i : ℝ)) = 1 / (base i : ℝ) := by
      ring
    rw [hsub, abs_of_pos (by positivity)] at htri
    exact htri
  have h2 : 1 / (2 * (base i : ℝ)) = (1 / (base i : ℝ)) / 2 := by ring
  linarith

lemma tendsto_starDiscrepancy_iff {d : ℕ} (base : Fin d → ℕ) (perm : Fin d → ℕ → ℕ → ℕ)
    (r L : ℕ) (hbase : ∀ i, 2 ≤ base i)
    (hpair : ∀ i j, i ≠ j → Nat.Coprime (base i) (base j))
    (hperm : ValidDigitMaps base perm) :
    Tendsto (starDiscrepancy (leaped base perm r L)) atTop (𝓝 0) ↔
      ∀ i, Nat.Coprime (base i) L := by
  constructor
  · intro htend i
    by_contra hnot
    have hpos : (0 : ℝ) < 1 / (2 * (base i : ℝ)) := by
      have := hbase i
      have : (0 : ℝ) < (base i : ℝ) := by exact_mod_cast (show 0 < base i by omega)
      positivity
    have hev := (Metric.tendsto_atTop.mp htend) (1 / (2 * (base i : ℝ))) hpos
    obtain ⟨N₀, hN₀⟩ := hev
    have hN1 := hN₀ (max N₀ 1) (le_max_left _ _)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (starDiscrepancy_nonneg _ _)] at hN1
    have hge := starDiscrepancy_ge_of_not_coprime base perm r L (max N₀ 1) i hbase hperm hnot
      (lt_of_lt_of_le Nat.zero_lt_one (le_max_right _ _))
    linarith
  · intro hLcop
    rw [Metric.tendsto_atTop]
    intro ε hε
    -- Choose uniform exponent E such that d / 2^E < ε / 2
    obtain ⟨E, hE⟩ : ∃ E : ℕ, (d : ℝ) / (2 : ℝ) ^ E < ε / 2 := by
      have ht : Tendsto (fun E : ℕ => (d : ℝ) * ((1 / 2 : ℝ) ^ E)) atTop (𝓝 ((d : ℝ) * 0)) :=
        (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul (d : ℝ)
      rw [mul_zero] at ht
      obtain ⟨E, hE⟩ := (Metric.tendsto_atTop.mp ht) (ε / 2) (by linarith)
      refine ⟨E, ?_⟩
      have h := hE E le_rfl
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h
      simpa [div_eq_mul_inv, one_div, inv_pow] using h
    set K : ℝ := ∏ i : Fin d, (1 + ((base i : ℝ) - 1) * (E : ℝ))
    have hK_nn : 0 ≤ K := Finset.prod_nonneg fun i _ => by
      have : (2 : ℝ) ≤ (base i : ℝ) := by exact_mod_cast hbase i
      nlinarith [Nat.cast_nonneg (α := ℝ) E]
    obtain ⟨N₀, hN₀⟩ := exists_nat_gt (K / (ε / 2))
    refine ⟨max N₀ 1, fun N hN => ?_⟩
    have hN_pos : 0 < N := lt_of_lt_of_le Nat.zero_lt_one (le_trans (le_max_right _ _) hN)
    have hN_rpos : (0 : ℝ) < N := by exact_mod_cast hN_pos
    have hN_gt : K / (ε / 2) < (N : ℝ) :=
      lt_of_lt_of_le hN₀ (by exact_mod_cast le_trans (le_max_left _ _) hN)
    have hKN : K / (N : ℝ) < ε / 2 := by
      rw [div_lt_iff₀ hN_rpos]
      have := (div_lt_iff₀ (show (0 : ℝ) < ε / 2 by linarith)).mp hN_gt
      linarith
    have hsum_le : ∑ i : Fin d, 1 / (base i : ℝ) ^ E ≤ (d : ℝ) / (2 : ℝ) ^ E := by
      calc ∑ i : Fin d, 1 / (base i : ℝ) ^ E
          ≤ ∑ _i : Fin d, 1 / (2 : ℝ) ^ E := by
            refine Finset.sum_le_sum fun i _ => ?_
            refine div_le_div_of_nonneg_left zero_le_one (by positivity) ?_
            exact pow_le_pow_left₀ (by norm_num) (by exact_mod_cast hbase i) E
        _ = (d : ℝ) / (2 : ℝ) ^ E := by simp [div_eq_mul_inv]
    have hdisc := starDiscrepancy_le_of_coprime base perm r L N (fun _ => E) hbase hpair hperm hLcop hN_pos
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (starDiscrepancy_nonneg _ _)]
    linarith

/-! ## Section 5: Part 2 — Ordinary Halton High-Dimensional Correlation -/

lemma ordinary_eq_div_of_lt {d : ℕ} (base : Fin d → ℕ) (i : Fin d) (k : ℕ)
    (hbase : 2 ≤ base i) (hk : k + 1 < base i) :
    ordinary base k i = ((k + 1 : ℕ) : ℝ) / (base i : ℝ) := by
  unfold ordinary leaped halton
  have h1 : 1 + 1 * k = k + 1 := by omega
  rw [h1]
  have hdig : Nat.digits (base i) (k + 1) = [k + 1] :=
    Nat.digits_of_lt (base i) (k + 1) (by omega) hk
  rw [hdig]
  simp [Nat.mod_eq_of_lt hk]

lemma ordinary_correlation_and_discrepancy {d N : ℕ} (base : Fin d → ℕ) (i j : Fin d)
    (hbase : ∀ k, 2 ≤ base k) (hN : 0 < N) (hij : i ≠ j)
    (hNi : N < base i) (hNj : N < base j) :
    (∀ k < N, (base i : ℝ) * ordinary base k i = (base j : ℝ) * ordinary base k j) ∧
      (1 / 4 : ℝ) - 1 / (2 * (N : ℝ)) ≤ starDiscrepancy (ordinary base) N := by
  have hbi_pos : (0 : ℝ) < (base i : ℝ) := by exact_mod_cast (show 0 < base i by have := hbase i; omega)
  have hbj_pos : (0 : ℝ) < (base j : ℝ) := by exact_mod_cast (show 0 < base j by have := hbase j; omega)
  have hcorr : ∀ k < N, (base i : ℝ) * ordinary base k i = (base j : ℝ) * ordinary base k j := by
    intro k hk
    rw [ordinary_eq_div_of_lt base i k (hbase i) (by omega),
        ordinary_eq_div_of_lt base j k (hbase j) (by omega),
        mul_div_cancel₀ _ (ne_of_gt hbi_pos), mul_div_cancel₀ _ (ne_of_gt hbj_pos)]
  refine ⟨hcorr, ?_⟩
  -- Lower bound using t_i = (⌊N/2⌋ + 1/2) / base i, t_j = (⌊N/2⌋ + 1/2) / base j, t_r = 1 for r ∉ {i, j}
  classical
  set m := N / 2
  let t : Fin d → ℝ := fun r =>
    if r = i then ((m : ℝ) + 1 / 2) / (base i : ℝ)
    else if r = j then ((m : ℝ) + 1 / 2) / (base j : ℝ)
    else 1
  have hm_le_N : m ≤ N := Nat.div_le_self N 2
  have h2m_le : 2 * m ≤ N := Nat.mul_div_le N 2
  have hN_le_2m1 : N ≤ 2 * m + 1 := by omega
  have ht_mem : ∀ r, t r ∈ Set.Icc (0 : ℝ) 1 := by
    intro r; simp only [t]
    split_ifs
    · refine ⟨by positivity, (div_le_one hbi_pos).mpr ?_⟩
      have : (m : ℝ) + 1 ≤ (base i : ℝ) := by exact_mod_cast (show m + 1 ≤ base i by omega)
      linarith
    · refine ⟨by positivity, (div_le_one hbj_pos).mpr ?_⟩
      have : (m : ℝ) + 1 ≤ (base j : ℝ) := by exact_mod_cast (show m + 1 ≤ base j by omega)
      linarith
    · exact ⟨zero_le_one, le_rfl⟩
  have hvalid : ValidDigitMaps base (fun _ _ digit => digit) :=
    fun r _ => ⟨rfl, Set.bijOn_id _⟩
  have hcnt : boxCount (ordinary base) N t = m := by
    unfold boxCount
    have heq : (Finset.range N).filter (fun k => ∀ r, ordinary base k r < t r) = Finset.range m := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_range]
      constructor
      · rintro ⟨hkN, hkt⟩
        have hki := hkt i
        rw [ordinary_eq_div_of_lt base i k (hbase i) (by omega)] at hki
        simp only [t, if_pos rfl] at hki
        have hlt : ((k + 1 : ℕ) : ℝ) < (m : ℝ) + 1 / 2 := (div_lt_div_iff_of_pos_right hbi_pos).mp hki
        have hlt' : ((k + 1 : ℕ) : ℝ) < ((m + 1 : ℕ) : ℝ) := by push_cast at hlt ⊢; linarith
        have : k + 1 < m + 1 := by exact_mod_cast hlt'
        omega
      · intro hkm
        refine ⟨lt_of_lt_of_le hkm hm_le_N, fun r => ?_⟩
        simp only [t]
        split_ifs with hri hrj
        · subst hri
          rw [ordinary_eq_div_of_lt base r k (hbase r) (by omega)]
          refine div_lt_div_of_pos_right ?_ hbi_pos
          have : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
          linarith
        · subst hrj
          rw [ordinary_eq_div_of_lt base r k (hbase r) (by omega)]
          refine div_lt_div_of_pos_right ?_ hbj_pos
          have : ((k + 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hkm
          linarith
        · exact halton_lt_one base _ hbase hvalid _ r
    rw [heq, Finset.card_range]
  have hprod : ∏ r, t r = (((m : ℝ) + 1 / 2) / (base i : ℝ)) * (((m : ℝ) + 1 / 2) / (base j : ℝ)) := by
    have h1 : ∏ r : Fin d, t r =
        t i * ∏ r ∈ Finset.univ.erase i, t r :=
      (Finset.mul_prod_erase Finset.univ t (Finset.mem_univ i)).symm
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.symm, Finset.mem_univ j⟩
    have h2 : ∏ r ∈ Finset.univ.erase i, t r =
        t j * ∏ r ∈ (Finset.univ.erase i).erase j, t r :=
      (Finset.mul_prod_erase _ t hj_mem).symm
    have h3 : ∏ r ∈ (Finset.univ.erase i).erase j, t r = 1 := by
      refine Finset.prod_eq_one fun r hr => ?_
      simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hr
      simp [t, hr.1, hr.2]
    rw [h1, h2, h3, mul_one]
    simp [t, hij.symm]
  have hprod_le : ∏ r, t r ≤ 1 / 4 := by
    rw [hprod]
    have hN1_pos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    have hbi_ge : (N : ℝ) + 1 ≤ (base i : ℝ) := by exact_mod_cast hNi
    have hbj_ge : (N : ℝ) + 1 ≤ (base j : ℝ) := by exact_mod_cast hNj
    have h2m1_le : 2 * (m : ℝ) + 1 ≤ (N : ℝ) + 1 := by exact_mod_cast (show 2 * m + 1 ≤ N + 1 by omega)
    have hhalf_i : ((m : ℝ) + 1 / 2) / (base i : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hbi_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hhalf_j : ((m : ℝ) + 1 / 2) / (base j : ℝ) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ hbj_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hnn_i : 0 ≤ ((m : ℝ) + 1 / 2) / (base i : ℝ) := by positivity
    have hnn_j : 0 ≤ ((m : ℝ) + 1 / 2) / (base j : ℝ) := by positivity
    nlinarith
  have hmN_ge : (1 / 2 : ℝ) - 1 / (2 * (N : ℝ)) ≤ (m : ℝ) / (N : ℝ) := by
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
    have hcast : (N : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast hN_le_2m1
    rw [sub_le_iff_le_add]
    have : (1 / 2 : ℝ) ≤ (m : ℝ) / (N : ℝ) + 1 / (2 * (N : ℝ)) := by
      rw [← mul_le_mul_iff_right₀ (show (0 : ℝ) < 2 * (N : ℝ) by positivity)]
      field_simp [ne_of_gt hN_rpos]
      linarith
    linarith
  have hle_sup : |(boxCount (ordinary base) N t : ℝ) / N - ∏ r, t r| ≤
      starDiscrepancy (ordinary base) N :=
    le_csSup (starDiscrepancy_bddAbove _ _) ⟨t, ht_mem, rfl⟩
  rw [hcnt] at hle_sup
  exact le_trans (by linarith) (le_trans (le_abs_self _) hle_sup)

/-! ## Section 6: Parts 3 and 4 — Concrete Finite Box Counts (190 and 297) -/

lemma ordinary_two_digit {d : ℕ} (base : Fin d → ℕ) (i : Fin d) (k : ℕ)
    (hbase : ∀ j, 2 ≤ base j) (hk : k + 1 < base i ^ 2) :
    ordinary base k i =
      ((base i * ((k + 1) % base i) + (k + 1) / base i : ℕ) : ℝ) / (base i : ℝ) ^ 2 := by
  have hbi : 2 ≤ base i := hbase i
  have hlen : (Nat.digits (base i) (k + 1)).length ≤ 2 := by
    rw [Nat.digits_len (base i) (k + 1) (by omega) (by omega)]
    have hlog : Nat.log (base i) (k + 1) < 2 := Nat.log_lt_of_lt_pow (by omega) hk
    omega
  unfold ordinary leaped
  have h1 : 1 + 1 * k = k + 1 := by omega
  rw [h1]
  rw [halton_eq_sum_of_le base (fun _ _ digit => digit) hbase
      (fun _ _ => ⟨rfl, Set.bijOn_id _⟩) (k + 1) i hlen]
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  have hdiv_lt : (k + 1) / base i < base i := by
    rw [Nat.div_lt_iff_lt_mul (by omega : 0 < base i), ← sq]
    exact hk
  simp only [pow_zero, Nat.div_one, pow_one, Nat.mod_eq_of_lt hdiv_lt]
  have hb0 : (base i : ℝ) ≠ 0 := by exact_mod_cast (show base i ≠ 0 by omega)
  push_cast
  field_simp [hb0]

lemma boxCount_two_digit_eq (b0 b1 N p0 q0 p1 q1 : ℕ)
    (hb0 : 2 ≤ b0) (hb1 : 2 ≤ b1) (hq0 : 0 < q0) (hq1 : 0 < q1)
    (hN0 : N < b0 ^ 2) (hN1 : N < b1 ^ 2) :
    boxCount (ordinary (fun i : Fin 2 => if i = 0 then b0 else b1)) N
        (fun i : Fin 2 => if i = 0 then (p0 : ℝ) / (q0 : ℝ) else (p1 : ℝ) / (q1 : ℝ)) =
      ((Finset.range N).filter (fun k =>
        q0 * (b0 * ((k + 1) % b0) + (k + 1) / b0) < p0 * b0 ^ 2 ∧
        q1 * (b1 * ((k + 1) % b1) + (k + 1) / b1) < p1 * b1 ^ 2)).card := by
  classical
  unfold boxCount
  congr 1
  ext k
  simp only [Finset.mem_filter, Finset.mem_range]
  refine and_congr_right fun hk => ?_
  have hbase : ∀ i : Fin 2, 2 ≤ (if i = 0 then b0 else b1) := by
    intro i; fin_cases i <;> simpa
  have h0 := ordinary_two_digit (fun i : Fin 2 => if i = 0 then b0 else b1) 0 k hbase (by simpa using (show k + 1 ≤ N by omega).trans_lt hN0)
  have h1 := ordinary_two_digit (fun i : Fin 2 => if i = 0 then b0 else b1) 1 k hbase (by simpa using (show k + 1 ≤ N by omega).trans_lt hN1)
  have hb0_pos : (0 : ℝ) < (b0 : ℝ) ^ 2 := by
    have : (0 : ℝ) < (b0 : ℝ) := by exact_mod_cast (show 0 < b0 by omega)
    positivity
  have hb1_pos : (0 : ℝ) < (b1 : ℝ) ^ 2 := by
    have : (0 : ℝ) < (b1 : ℝ) := by exact_mod_cast (show 0 < b1 by omega)
    positivity
  have hq0_pos : (0 : ℝ) < (q0 : ℝ) := by exact_mod_cast hq0
  have hq1_pos : (0 : ℝ) < (q1 : ℝ) := by exact_mod_cast hq1
  rw [Fin.forall_fin_two]
  simp only [↓reduceIte, Fin.one_eq_zero_iff, OfNat.ofNat_ne_one, not_false_eq_true] at h0 h1 ⊢
  rw [h0, h1, div_lt_div_iff₀ hb0_pos hq0_pos, div_lt_div_iff₀ hb1_pos hq1_pos]
  constructor
  · rintro ⟨ha, hb⟩
    constructor
    · have : ((q0 * (b0 * ((k + 1) % b0) + (k + 1) / b0) : ℕ) : ℝ) < ((p0 * b0 ^ 2 : ℕ) : ℝ) := by
        push_cast at ha ⊢; linarith
      exact_mod_cast this
    · have : ((q1 * (b1 * ((k + 1) % b1) + (k + 1) / b1) : ℕ) : ℝ) < ((p1 * b1 ^ 2 : ℕ) : ℝ) := by
        push_cast at hb ⊢; linarith
      exact_mod_cast this
  · rintro ⟨ha, hb⟩
    constructor
    · have : ((q0 * (b0 * ((k + 1) % b0) + (k + 1) / b0) : ℕ) : ℝ) < ((p0 * b0 ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast ha
      push_cast at this ⊢; linarith
    · have : ((q1 * (b1 * ((k + 1) % b1) + (k + 1) / b1) : ℕ) : ℝ) < ((p1 * b1 ^ 2 : ℕ) : ℝ) := by
        exact_mod_cast hb
      push_cast at this ⊢; linarith

/-- Two-level block counter (recursion depth ≤ 50) for fast kernel evaluation. -/
def checkTwoDigit (b0 b1 p0 q0 p1 q1 k : ℕ) : Bool :=
  decide (q0 * (b0 * ((k + 1) % b0) + (k + 1) / b0) < p0 * b0 ^ 2 ∧
          q1 * (b1 * ((k + 1) % b1) + (k + 1) / b1) < p1 * b1 ^ 2)

def countRange (b0 b1 p0 q0 p1 q1 start : ℕ) : ℕ → ℕ
  | 0 => 0
  | len + 1 =>
    (if checkTwoDigit b0 b1 p0 q0 p1 q1 (start + len) then 1 else 0) +
      countRange b0 b1 p0 q0 p1 q1 start len

def countBlocks (b0 b1 p0 q0 p1 q1 step : ℕ) : ℕ → ℕ
  | 0 => 0
  | m + 1 => countRange b0 b1 p0 q0 p1 q1 (m * step) step + countBlocks b0 b1 p0 q0 p1 q1 step m

lemma countRange_eq (b0 b1 p0 q0 p1 q1 start len : ℕ) :
    countRange b0 b1 p0 q0 p1 q1 start len =
      ((Finset.Ico start (start + len)).filter (fun k =>
        q0 * (b0 * ((k + 1) % b0) + (k + 1) / b0) < p0 * b0 ^ 2 ∧
        q1 * (b1 * ((k + 1) % b1) + (k + 1) / b1) < p1 * b1 ^ 2)).card := by
  induction len with
  | zero => simp [countRange]
  | succ len ih =>
    have hIco : Finset.Ico start (start + len + 1) = insert (start + len) (Finset.Ico start (start + len)) := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [countRange, ih, ← Nat.add_assoc, hIco, Finset.filter_insert]
    have hnot : start + len ∉ (Finset.Ico start (start + len)).filter (fun k =>
        q0 * (b0 * ((k + 1) % b0) + (k + 1) / b0) < p0 * b0 ^ 2 ∧
        q1 * (b1 * ((k + 1) % b1) + (k + 1) / b1) < p1 * b1 ^ 2) := by
      simp
    by_cases h : q0 * (b0 * ((start + len + 1) % b0) + (start + len + 1) / b0) < p0 * b0 ^ 2 ∧
        q1 * (b1 * ((start + len + 1) % b1) + (start + len + 1) / b1) < p1 * b1 ^ 2
    · simp only [checkTwoDigit, decide_eq_true_eq.mpr h, ↓reduceIte, if_pos h,
                 Finset.card_insert_of_notMem hnot]
      omega
    · simp only [checkTwoDigit, decide_eq_false h, Bool.false_eq_true, ↓reduceIte, if_neg h, zero_add]

lemma countBlocks_eq (b0 b1 p0 q0 p1 q1 step m : ℕ) :
    countBlocks b0 b1 p0 q0 p1 q1 step m =
      ((Finset.range (m * step)).filter (fun k =>
        q0 * (b0 * ((k + 1) % b0) + (k + 1) / b0) < p0 * b0 ^ 2 ∧
        q1 * (b1 * ((k + 1) % b1) + (k + 1) / b1) < p1 * b1 ^ 2)).card := by
  induction m with
  | zero => simp [countBlocks]
  | succ m ih =>
    rw [countBlocks, countRange_eq, ih, Nat.succ_mul]
    have hunion : Finset.range (m * step + step) = Finset.range (m * step) ∪ Finset.Ico (m * step) (m * step + step) := by
      ext k; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (m * step)) (Finset.Ico (m * step) (m * step + step)) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      simp only [Finset.mem_range, Finset.mem_Ico] at hk1 hk2; omega
    rw [hunion, Finset.filter_union, Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), add_comm]

lemma boxCount_41_43 :
    boxCount (ordinary (fun i : Fin 2 => if i = 0 then 41 else 43)) 500
      (fun i => if i = 0 then 3 / 4 else 2 / 5) = 190 := by
  have h := boxCount_two_digit_eq 41 43 500 3 4 2 5 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h
  rw [h]
  have hc := countBlocks_eq 41 43 3 4 2 5 50 10
  norm_num at hc
  rw [← hc]
  rfl

lemma boxCount_59_61 :
    boxCount (ordinary (fun i : Fin 2 => if i = 0 then 59 else 61)) 1000
      (fun i => if i = 0 then 7 / 10 else 3 / 10) = 297 := by
  have h := boxCount_two_digit_eq 59 61 1000 7 10 3 10 (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at h
  rw [h]
  have hc := countBlocks_eq 59 61 7 10 3 10 50 20
  norm_num at hc
  rw [← hc]
  rfl

end Mo97700Proof

theorem OMA.solution : type_of% @OMA.S_mo_97700.main := by
  refine ⟨?_, ?_, Mo97700Proof.boxCount_41_43, Mo97700Proof.boxCount_59_61⟩
  · intro d base perm r L hbase hpair hperm _hL
    refine ⟨?_, ?_, ?_⟩
    · intro hLcop
      exact ⟨fun a e ha => Mo97700Proof.leaped_inElementaryBox_iff base perm r L hbase hpair hperm hLcop a e ha,
             fun N e hN => Mo97700Proof.starDiscrepancy_le_of_coprime base perm r L N e hbase hpair hperm hLcop hN⟩
    · intro i hnot N hN
      exact Mo97700Proof.starDiscrepancy_ge_of_not_coprime base perm r L N i hbase hperm hnot hN
    · exact Mo97700Proof.tendsto_starDiscrepancy_iff base perm r L hbase hpair hperm
  · intro d N base i j hbase hN hij hNi hNj
    exact Mo97700Proof.ordinary_correlation_and_discrepancy base i j hbase hN hij hNi hNj

