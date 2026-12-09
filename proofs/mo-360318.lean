import OMAStatements.S_mo_360318

open Filter Topology

private def imp (c α : ℝ) : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | k + 2 => c * imp c α (k + 1) - α * imp c α k

private lemma imp_zero (c α : ℝ) : imp c α 0 = 0 := rfl
private lemma imp_one (c α : ℝ) : imp c α 1 = 1 := rfl
private lemma imp_two (c α : ℝ) : imp c α 2 = c := by simp [imp]
private lemma imp_add_two (c α : ℝ) (k : ℕ) :
    imp c α (k + 2) = c * imp c α (k + 1) - α * imp c α k := rfl

private def lyap (c α x y : ℝ) : ℝ :=
  (1 + α) * x ^ 2 - 2 * c * α * x * y + (1 + α) * α ^ 2 * y ^ 2

private lemma lyap_nonneg {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (x y : ℝ) :
    0 ≤ lyap (1 + α - β) α x y := by
  let c := 1 + α - β
  let r := c / (1 + α)
  have h1α : 0 < 1 + α := by linarith
  have hr0 : 0 < r := div_pos (by dsimp only [c]; linarith) h1α
  have hr1 : r < 1 := (div_lt_one h1α).mpr (by dsimp only [c]; linarith)
  have hEq : lyap c α x y =
      (1 + α) * ((x - α * r * y) ^ 2 + α ^ 2 * (1 - r ^ 2) * y ^ 2) := by
    unfold lyap
    have hcr : c = (1 + α) * r := by dsimp only [r]; field_simp [h1α.ne']
    rw [hcr]
    ring
  rw [hEq]
  have h1r2 : 0 < 1 - r ^ 2 := by nlinarith
  positivity

private lemma lyap_step {c α : ℝ} (h1α : 1 + α ≠ 0) (x y : ℝ) :
    lyap c α x y - lyap c α (c * x - α * y) x =
      (1 + α) * (1 - α ^ 2) * (1 - (c / (1 + α)) ^ 2) * x ^ 2 := by
  unfold lyap
  field_simp [h1α]
  ring

private lemma hasSum_imp_sq {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let c := 1 + α - β
    let r := c / (1 + α)
    HasSum (fun k : ℕ => imp c α (k + 1) ^ 2) (1 / ((1 - α ^ 2) * (1 - r ^ 2))) := by
  intro c r
  have h1α : 0 < 1 + α := by linarith
  have hr0 : 0 < r := div_pos (by dsimp only [c]; linarith) h1α
  have hr1 : r < 1 := (div_lt_one h1α).mpr (by dsimp only [c]; linarith)
  have hC_pos : 0 < (1 + α) * (1 - α ^ 2) * (1 - r ^ 2) := by
    have : 0 < 1 - α ^ 2 := by nlinarith
    have : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  let C : ℝ := (1 + α) * (1 - α ^ 2) * (1 - r ^ 2)
  have htele : ∀ N : ℕ,
      C * ∑ k ∈ Finset.range N, imp c α (k + 1) ^ 2 =
        (1 + α) - lyap c α (imp c α (N + 1)) (imp c α N) := by
    intro N
    induction N with
    | zero =>
      simp [lyap, imp_zero, imp_one]
    | succ N ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hst := lyap_step (c := c) h1α.ne' (imp c α (N + 1)) (imp c α N)
      have hrec : c * imp c α (N + 1) - α * imp c α N = imp c α (N + 2) :=
        (imp_add_two c α N).symm
      rw [hrec] at hst
      dsimp only [C, r] at hst ⊢
      linarith
  have hsumm : Summable (fun k : ℕ => imp c α (k + 1) ^ 2) := by
    refine summable_of_sum_range_le (c := (1 + α) / C) (fun _ => sq_nonneg _) fun N => ?_
    have h1 := htele N
    have hnn := lyap_nonneg hα0 hβ0 hβ1 (imp c α (N + 1)) (imp c α N)
    rw [le_div_iff₀' hC_pos]
    linarith
  have hzero : Tendsto (fun k : ℕ => imp c α (k + 1)) atTop (nhds 0) := by
    have hsq := hsumm.tendsto_atTop_zero
    rw [Metric.tendsto_atTop] at hsq ⊢
    intro ε hε
    obtain ⟨N, hN⟩ := hsq (ε ^ 2) (sq_pos_of_pos hε)
    refine ⟨N, fun k hk => ?_⟩
    have h1 := hN k hk
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at h1
    rw [Real.dist_eq, sub_zero]
    have h2 : |imp c α (k + 1)| ^ 2 < ε ^ 2 := by rwa [sq_abs]
    nlinarith [abs_nonneg (imp c α (k + 1))]
  have hzero0 : Tendsto (fun k : ℕ => imp c α k) atTop (nhds 0) :=
    (tendsto_add_atTop_iff_nat 1).mp hzero
  have hlyap_zero : Tendsto (fun N : ℕ => lyap c α (imp c α (N + 1)) (imp c α N)) atTop (nhds 0) := by
    have h1 : Tendsto (fun N : ℕ => (1 + α) * imp c α (N + 1) ^ 2) atTop (nhds 0) := by
      simpa using (hzero.pow 2).const_mul (1 + α)
    have h2 : Tendsto (fun N : ℕ => 2 * c * α * imp c α (N + 1) * imp c α N) atTop (nhds 0) := by
      have := (hzero.mul hzero0).const_mul (2 * c * α)
      simp only [mul_zero] at this
      exact this.congr fun N => by ring
    have h3 : Tendsto (fun N : ℕ => (1 + α) * α ^ 2 * imp c α N ^ 2) atTop (nhds 0) := by
      simpa using (hzero0.pow 2).const_mul ((1 + α) * α ^ 2)
    have hcomb := (h1.sub h2).add h3
    simp only [sub_zero, add_zero] at hcomb
    exact hcomb.congr fun N => by unfold lyap; ring
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => sq_nonneg _)]
  have hlim : Tendsto (fun N : ℕ => ((1 + α) - lyap c α (imp c α (N + 1)) (imp c α N)) / C)
      atTop (nhds (((1 + α) - 0) / C)) :=
    (tendsto_const_nhds.sub hlyap_zero).div_const C
  have hEq_lim : ((1 + α) - 0) / C = 1 / ((1 - α ^ 2) * (1 - r ^ 2)) := by
    dsimp only [C]
    field_simp [h1α.ne']
    ring
  rw [hEq_lim] at hlim
  refine hlim.congr fun N => ?_
  rw [← htele N, mul_div_cancel_left₀ _ hC_pos.ne']

private lemma conv_formula {α β L : ℝ} {a b : ℕ → ℝ}
    (ha : ∀ n, a (n + 2) = (1 + α - β) ^ 2 * a (n + 1) - 2 * α * (1 + α - β) * b (n + 1) +
      α ^ 2 * a n + L / a (n + 1))
    (hb : ∀ n, b (n + 1) = (1 + α - β) * a n - α * b n)
    (h01 : a 0 = b 0) (h02 : a 0 = a 1) :
    let c := 1 + α - β
    ∀ n : ℕ,
      (a (n + 1) = a 0 * (imp c α (n + 1) ^ 2 - 2 * α * (1 - β) * imp c α (n + 1) * imp c α n +
        α ^ 2 * imp c α n ^ 2) +
        ∑ k ∈ Finset.range n, imp c α (n - k) ^ 2 * (L / a (k + 1))) ∧
      (b (n + 1) = a 0 * (imp c α (n + 1) * imp c α n -
        α * (1 - β) * (imp c α (n + 1) * (if n = 0 then 0 else imp c α (n - 1)) +
          imp c α n ^ 2) +
        α ^ 2 * imp c α n * (if n = 0 then 0 else imp c α (n - 1)) +
        (if n = 0 then 1 - β else 0)) +
        ∑ k ∈ Finset.range n, imp c α (n - k) * imp c α (n - 1 - k) * (L / a (k + 1))) := by
  intro c
  -- Cleaner: prove via 3-component linear recursion using P_n = (a(n+1), b(n+1), a(n))
  let homA : ℕ → ℝ := fun n =>
    a 0 * (imp c α (n + 1) ^ 2 - 2 * α * (1 - β) * imp c α (n + 1) * imp c α n +
      α ^ 2 * imp c α n ^ 2)
  have hmain : ∀ n : ℕ,
      (a (n + 1) = homA n + ∑ k ∈ Finset.range n, imp c α (n - k) ^ 2 * (L / a (k + 1))) ∧
      (b (n + 1) = a 0 * (if n = 0 then 1 - β else
        imp c α (n + 1) * imp c α n - α * (1 - β) * (imp c α (n + 1) * imp c α (n - 1) + imp c α n ^ 2) +
        α ^ 2 * imp c α n * imp c α (n - 1)) +
        ∑ k ∈ Finset.range n, imp c α (n - k) * imp c α (n - 1 - k) * (L / a (k + 1))) ∧
      (a n = a 0 * (if n = 0 then 1 else
        imp c α n ^ 2 - 2 * α * (1 - β) * imp c α n * imp c α (n - 1) +
        α ^ 2 * imp c α (n - 1) ^ 2) +
        ∑ k ∈ Finset.range n, imp c α (n - 1 - k) ^ 2 * (L / a (k + 1))) := by
    intro n
    induction n with
    | zero =>
      refine ⟨?_, ?_, ?_⟩
      · simp [homA, imp_zero, imp_one, h02]
      · have hb1 := hb 0
        rw [← h01] at hb1
        simp only [↓reduceIte, Finset.range_zero, Finset.sum_empty, add_zero]
        linear_combination hb1
      · simp
    | succ n ih =>
      rcases ih with ⟨iha1, ihb1, iha0⟩
      have hA : a (n + 2) = homA (n + 1) +
          ∑ k ∈ Finset.range (n + 1), imp c α (n + 1 - k) ^ 2 * (L / a (k + 1)) := by
        rw [ha n, Finset.sum_range_succ,
            show n + 1 - n = 1 by omega, imp_one, one_pow, one_mul]
        conv_lhs => lhs; rw [iha1, ihb1, iha0]
        have hsum_step :
            c ^ 2 * (∑ k ∈ Finset.range n, imp c α (n - k) ^ 2 * (L / a (k + 1))) -
            2 * α * c * (∑ k ∈ Finset.range n, imp c α (n - k) * imp c α (n - 1 - k) * (L / a (k + 1))) +
            α ^ 2 * (∑ k ∈ Finset.range n, imp c α (n - 1 - k) ^ 2 * (L / a (k + 1))) =
            ∑ k ∈ Finset.range n, imp c α (n + 1 - k) ^ 2 * (L / a (k + 1)) := by
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
              ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hrec : imp c α (n + 1 - k) = c * imp c α (n - k) - α * imp c α (n - 1 - k) := by
            by_cases hkn : k + 1 = n
            · subst hkn
              rw [show k + 1 + 1 - k = 2 by omega, show k + 1 - k = 1 by omega,
                  show k + 1 - 1 - k = 0 by omega, imp_zero, imp_one, imp_two]
              ring
            · have h2 : n + 1 - k = (n - 1 - k) + 2 := by omega
              have h1 : n - k = (n - 1 - k) + 1 := by omega
              rw [h2, h1, imp_add_two]
          rw [hrec]
          ring
        have hhom_step :
            c ^ 2 * homA n -
            2 * α * c * (a 0 * (if n = 0 then 1 - β else
              imp c α (n + 1) * imp c α n - α * (1 - β) * (imp c α (n + 1) * imp c α (n - 1) + imp c α n ^ 2) +
              α ^ 2 * imp c α n * imp c α (n - 1))) +
            α ^ 2 * (a 0 * (if n = 0 then 1 else
              imp c α n ^ 2 - 2 * α * (1 - β) * imp c α n * imp c α (n - 1) +
              α ^ 2 * imp c α (n - 1) ^ 2)) =
            homA (n + 1) := by
          cases n with
          | zero =>
            simp only [homA, ↓reduceIte, zero_add, show (0 : ℕ) + 2 = 2 by rfl,
              imp_zero, imp_one, imp_two]
            ring
          | succ m =>
            simp only [homA, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hrec1 : imp c α (m + 3) = c * imp c α (m + 2) - α * imp c α (m + 1) :=
              imp_add_two c α (m + 1)
            have hrec2 : imp c α (m + 2) = c * imp c α (m + 1) - α * imp c α m :=
              imp_add_two c α m
            rw [hrec1, hrec2]
            ring
        linear_combination hhom_step + hsum_step
      have hB : b (n + 2) = a 0 * (if n + 1 = 0 then 1 - β else
            imp c α (n + 2) * imp c α (n + 1) -
            α * (1 - β) * (imp c α (n + 2) * imp c α n + imp c α (n + 1) ^ 2) +
            α ^ 2 * imp c α (n + 1) * imp c α n) +
          ∑ k ∈ Finset.range (n + 1), imp c α (n + 1 - k) * imp c α (n - k) * (L / a (k + 1)) := by
        rw [hb (n + 1), iha1, ihb1, Finset.sum_range_succ]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.sub_self,
          imp_zero, mul_zero, zero_mul, add_zero]
        have hsum_step :
            c * (∑ k ∈ Finset.range n, imp c α (n - k) ^ 2 * (L / a (k + 1))) -
            α * (∑ k ∈ Finset.range n, imp c α (n - k) * imp c α (n - 1 - k) * (L / a (k + 1))) =
            ∑ k ∈ Finset.range n, imp c α (n + 1 - k) * imp c α (n - k) * (L / a (k + 1)) := by
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun k hk => ?_
          rw [Finset.mem_range] at hk
          have hrec : imp c α (n + 1 - k) = c * imp c α (n - k) - α * imp c α (n - 1 - k) := by
            by_cases hkn : k + 1 = n
            · subst hkn
              rw [show k + 1 + 1 - k = 2 by omega, show k + 1 - k = 1 by omega,
                  show k + 1 - 1 - k = 0 by omega, imp_zero, imp_one, imp_two]
              ring
            · have h2 : n + 1 - k = (n - 1 - k) + 2 := by omega
              have h1 : n - k = (n - 1 - k) + 1 := by omega
              rw [h2, h1, imp_add_two]
          rw [hrec]
          ring
        have hhom_step :
            c * homA n -
            α * (a 0 * (if n = 0 then 1 - β else
              imp c α (n + 1) * imp c α n - α * (1 - β) * (imp c α (n + 1) * imp c α (n - 1) + imp c α n ^ 2) +
              α ^ 2 * imp c α n * imp c α (n - 1))) =
            a 0 * (imp c α (n + 2) * imp c α (n + 1) -
              α * (1 - β) * (imp c α (n + 2) * imp c α n + imp c α (n + 1) ^ 2) +
              α ^ 2 * imp c α (n + 1) * imp c α n) := by
          cases n with
          | zero =>
            simp only [homA, ↓reduceIte, zero_add, show (0 : ℕ) + 2 = 2 by rfl,
              imp_zero, imp_one, imp_two]
            ring
          | succ m =>
            simp only [homA, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
            have hrec1 : imp c α (m + 3) = c * imp c α (m + 2) - α * imp c α (m + 1) :=
              imp_add_two c α (m + 1)
            have hrec2 : imp c α (m + 2) = c * imp c α (m + 1) - α * imp c α m :=
              imp_add_two c α m
            rw [hrec1, hrec2]
            ring
        linear_combination hhom_step + hsum_step
      have hC : a (n + 1) = a 0 * (if n + 1 = 0 then 1 else
            imp c α (n + 1) ^ 2 - 2 * α * (1 - β) * imp c α (n + 1) * imp c α n +
            α ^ 2 * imp c α n ^ 2) +
          ∑ k ∈ Finset.range (n + 1), imp c α (n - k) ^ 2 * (L / a (k + 1)) := by
        rw [Finset.sum_range_succ]
        simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, Nat.sub_self,
          imp_zero, zero_pow (by norm_num : 2 ≠ 0), zero_mul, add_zero]
        exact iha1
      exact ⟨hA, hB, hC⟩
  intro n
  refine ⟨(hmain n).1, ?_⟩
  have hb_eq := (hmain n).2.1
  cases n with
  | zero =>
    simpa [imp_zero, imp_one] using hb_eq
  | succ m =>
    simpa using hb_eq

private lemma fixed_conv_identity {α β : ℝ} (hα0 : 0 < α) (hα1 : α < 1) (hβ0 : 0 < β) (hβ1 : β < 1) :
    let c := 1 + α - β
    let r := c / (1 + α)
    let S := 1 / ((1 - α ^ 2) * (1 - r ^ 2))
    ∀ n : ℕ,
      (imp c α (n + 1) ^ 2 - 2 * α * r * imp c α (n + 1) * imp c α n + α ^ 2 * imp c α n ^ 2) +
        (∑ k ∈ Finset.range n, imp c α (k + 1) ^ 2) / S = 1 := by
  intro c r S n
  have h1α : 0 < 1 + α := by linarith
  have hr0 : 0 < r := div_pos (by dsimp only [c]; linarith) h1α
  have hr1 : r < 1 := (div_lt_one h1α).mpr (by dsimp only [c]; linarith)
  have hS_pos : 0 < S := by
    dsimp only [S]
    have : 0 < 1 - α ^ 2 := by nlinarith
    have : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  have hC : (1 + α) / S = (1 + α) * (1 - α ^ 2) * (1 - r ^ 2) := by
    dsimp only [S]
    field_simp
  have hlyap : ∀ m : ℕ,
      (1 + α) * (imp c α (m + 1) ^ 2 - 2 * α * r * imp c α (m + 1) * imp c α m +
        α ^ 2 * imp c α m ^ 2) = lyap c α (imp c α (m + 1)) (imp c α m) := by
    intro m
    unfold lyap
    have hcr : c = (1 + α) * r := by dsimp only [r]; field_simp [h1α.ne']
    rw [hcr]
    ring
  have htele : (1 + α) * (1 - α ^ 2) * (1 - r ^ 2) * ∑ k ∈ Finset.range n, imp c α (k + 1) ^ 2 =
      (1 + α) - lyap c α (imp c α (n + 1)) (imp c α n) := by
    induction n with
    | zero => simp [lyap, imp_zero, imp_one]
    | succ m ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hst := lyap_step (c := c) h1α.ne' (imp c α (m + 1)) (imp c α m)
      have hrec : c * imp c α (m + 1) - α * imp c α m = imp c α (m + 2) :=
        (imp_add_two c α m).symm
      rw [hrec] at hst
      dsimp only [r] at hst ⊢
      linarith
  have hmul : (1 + α) * ((imp c α (n + 1) ^ 2 - 2 * α * r * imp c α (n + 1) * imp c α n +
        α ^ 2 * imp c α n ^ 2) + (∑ k ∈ Finset.range n, imp c α (k + 1) ^ 2) / S) = 1 + α := by
    rw [mul_add, hlyap n, mul_div_assoc', mul_div_right_comm, hC, htele]
    ring
  exact mul_left_cancel₀ h1α.ne' (by simpa using hmul)

private lemma conv_limit_eq_one {w ε x : ℕ → ℝ} {K : ℝ}
    (hK : 1 ≤ K) (hw0 : 0 < w 0) (hw1 : 0 < w 1) (hw_nn : ∀ j, 0 ≤ w j)
    (hw_sum : HasSum w 1) (hε_nn : ∀ n, 0 ≤ ε n) (hε_lim : Tendsto ε atTop (nhds 0))
    (hx_lo : ∀ n, 1 / K ≤ x n) (hx_hi : ∀ n, x n ≤ K)
    (hx_rec : ∀ n, x n = ε n + ∑ k ∈ Finset.range n, w (n - 1 - k) / x k) :
    Tendsto x atTop (nhds 1) := by
  have hx_pos : ∀ n, 0 < x n := fun n => lt_of_lt_of_le (by positivity) (hx_lo n)
  let m : ℝ := liminf x atTop
  let M : ℝ := limsup x atTop
  have hbdd_below : IsBoundedUnder (· ≥ ·) atTop x :=
    ⟨1 / K, eventually_map.mpr (Filter.Eventually.of_forall hx_lo)⟩
  have hbdd_above : IsBoundedUnder (· ≤ ·) atTop x :=
    ⟨K, eventually_map.mpr (Filter.Eventually.of_forall hx_hi)⟩
  have hcobdd_below : IsCoboundedUnder (· ≥ ·) atTop x :=
    hbdd_above.isCoboundedUnder_ge
  have hcobdd_above : IsCoboundedUnder (· ≤ ·) atTop x :=
    hbdd_below.isCoboundedUnder_le
  have hm_ge : 1 / K ≤ m := le_liminf_of_le hcobdd_below (Filter.Eventually.of_forall hx_lo)
  have hM_le : M ≤ K := limsup_le_of_le hcobdd_above (Filter.Eventually.of_forall hx_hi)
  have hm_le_M : m ≤ M := liminf_le_limsup hbdd_above hbdd_below
  have hm_pos : 0 < m := lt_of_lt_of_le (by positivity) hm_ge
  have hM_pos : 0 < M := lt_of_lt_of_le hm_pos hm_le_M
  -- Step 1: M ≤ 1 / m and 1 / M ≤ m, so m * M = 1
  have hM_le_inv_m : M ≤ 1 / m := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨m', hm'_pos, hm'_lt, hm'_inv⟩ : ∃ m' : ℝ, 0 < m' ∧ m' < m ∧ 1 / m' < 1 / m + δ / 2 := by
      have hcont : ContinuousAt (fun t : ℝ => 1 / t) m :=
        continuousAt_const.div continuousAt_id hm_pos.ne'
      have hev := hcont.tendsto.eventually (gt_mem_nhds (by linarith : 1 / m < 1 / m + δ / 2))
      rw [Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨η, hη, hη_spec⟩
      let m' := m - min (m / 2) (η / 2)
      refine ⟨m', by dsimp only [m']; linarith [min_le_left (m / 2) (η / 2)],
        by dsimp only [m']; linarith [lt_min (half_pos hm_pos) (half_pos hη)], ?_⟩
      apply hη_spec
      rw [Real.dist_eq]
      dsimp only [m']
      have hmin_pos : 0 < min (m / 2) (η / 2) := lt_min (half_pos hm_pos) (half_pos hη)
      rw [show m - min (m / 2) (η / 2) - m = -min (m / 2) (η / 2) by ring, abs_neg,
          abs_of_pos hmin_pos]
      linarith [min_le_right (m / 2) (η / 2)]
    have hev_m' : ∀ᶠ k in atTop, m' < x k := eventually_lt_of_lt_liminf hm'_lt hbdd_below
    rw [eventually_atTop] at hev_m'
    rcases hev_m' with ⟨N₀, hN₀⟩
    have htail_lim : Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico (n - N₀) n, w j) atTop (nhds 0) := by
      have hpart := hw_sum.tendsto_sum_nat
      have h1 : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, w j) - ∑ j ∈ Finset.range (n - N₀), w j)
          atTop (nhds (1 - 1)) := by
        refine hpart.sub ?_
        exact hpart.comp (tendsto_sub_atTop_nat N₀)
      rw [sub_self] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with n hn
      rw [Finset.sum_Ico_eq_sub _ (Nat.sub_le n N₀)]
    have hcomb_lim : Tendsto (fun n : ℕ => ε n + K * ∑ j ∈ Finset.Ico (n - N₀) n, w j)
        atTop (nhds 0) := by
      simpa using hε_lim.add (htail_lim.const_mul K)
    have hev_small := hcomb_lim.eventually (gt_mem_nhds (half_pos hδ))
    refine limsup_le_of_le hcobdd_above ?_
    filter_upwards [hev_small, eventually_ge_atTop N₀] with n hn_small hn_ge
    rw [hx_rec n]
    have hsplit : ∑ k ∈ Finset.range n, w (n - 1 - k) / x k =
        (∑ k ∈ Finset.range N₀, w (n - 1 - k) / x k) +
        ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) / x k :=
      (Finset.sum_range_add_sum_Ico _ hn_ge).symm
    rw [hsplit]
    have hpart1 : ∑ k ∈ Finset.range N₀, w (n - 1 - k) / x k ≤
        K * ∑ j ∈ Finset.Ico (n - N₀) n, w j := by
      have hle1 : ∑ k ∈ Finset.range N₀, w (n - 1 - k) / x k ≤
          ∑ k ∈ Finset.range N₀, K * w (n - 1 - k) := by
        refine Finset.sum_le_sum fun k _ => ?_
        rw [div_le_iff₀ (hx_pos k)]
        have : 1 ≤ K * x k := by
          have := mul_le_mul_of_nonneg_left (hx_lo k) (by linarith : 0 ≤ K)
          rwa [mul_one_div_cancel (by linarith : K ≠ 0)] at this
        nlinarith [hw_nn (n - 1 - k)]
      rw [← Finset.mul_sum] at hle1
      have hbij : ∑ k ∈ Finset.range N₀, w (n - 1 - k) = ∑ j ∈ Finset.Ico (n - N₀) n, w j := by
        refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_Ico]
          omega
        · intro k₁ hk₁ k₂ hk₂ heq
          rw [Finset.mem_range] at hk₁ hk₂
          omega
        · intro j hj
          rw [Finset.mem_Ico] at hj
          exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
        · intro _ _; rfl
      rwa [hbij] at hle1
    have hpart2 : ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) / x k ≤ 1 / m' := by
      have hle2 : ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) / x k ≤
          ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) * (1 / m') := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rw [div_eq_mul_one_div]
        exact mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le hm'_pos (hN₀ k hk.1).le) (hw_nn _)
      rw [← Finset.sum_mul] at hle2
      have hsum_le1 : ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) ≤ 1 := by
        have hbij : ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) = ∑ j ∈ Finset.range (n - N₀), w j := by
          refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
          · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
          · intro j hj; rw [Finset.mem_range] at hj; exact ⟨n - 1 - j, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro _ _; rfl
        rw [hbij]
        exact hw_sum.summable.sum_le_tsum (Finset.range (n - N₀)) (fun j _ => hw_nn j) |>.trans_eq hw_sum.tsum_eq
      calc ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) / x k
          ≤ (∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k)) * (1 / m') := hle2
        _ ≤ 1 * (1 / m') := mul_le_mul_of_nonneg_right hsum_le1 (by positivity)
        _ = 1 / m' := one_mul _
    linarith
  have hinv_M_le_m : 1 / M ≤ m := by
    refine le_of_forall_pos_le_add fun δ hδ => ?_
    obtain ⟨M', hM'_gt, hM'_inv⟩ : ∃ M' : ℝ, M < M' ∧ 1 / M - δ / 2 < 1 / M' := by
      have hcont : ContinuousAt (fun t : ℝ => 1 / t) M :=
        continuousAt_const.div continuousAt_id hM_pos.ne'
      have hev := hcont.tendsto.eventually (lt_mem_nhds (by linarith : 1 / M - δ / 2 < 1 / M))
      rw [Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨η, hη, hη_spec⟩
      refine ⟨M + η / 2, by linarith, ?_⟩
      apply hη_spec
      rw [Real.dist_eq, show M + η / 2 - M = η / 2 by ring, abs_of_pos (half_pos hη)]
      linarith
    have hM'_pos : 0 < M' := lt_trans hM_pos hM'_gt
    have hev_M' : ∀ᶠ k in atTop, x k < M' := eventually_lt_of_limsup_lt hM'_gt hbdd_above
    rw [eventually_atTop] at hev_M'
    rcases hev_M' with ⟨N₀, hN₀⟩
    have hpart_lim : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range (n - N₀), w j) * (1 / M'))
        atTop (nhds (1 * (1 / M'))) :=
      (hw_sum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat N₀)).mul_const (1 / M')
    rw [one_mul] at hpart_lim
    have hev_big := hpart_lim.eventually (lt_mem_nhds (by linarith : 1 / M - δ < 1 / M'))
    have hle_m : 1 / M - δ ≤ m := by
      refine le_liminf_of_le hcobdd_below ?_
      filter_upwards [hev_big, eventually_ge_atTop N₀] with n hn_big hn_ge
      rw [hx_rec n]
      have hsplit : ∑ k ∈ Finset.range n, w (n - 1 - k) / x k =
          (∑ k ∈ Finset.range N₀, w (n - 1 - k) / x k) +
          ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) / x k :=
        (Finset.sum_range_add_sum_Ico _ hn_ge).symm
      rw [hsplit]
      have hnn1 : 0 ≤ ∑ k ∈ Finset.range N₀, w (n - 1 - k) / x k :=
        Finset.sum_nonneg fun k _ => div_nonneg (hw_nn _) (hx_pos k).le
      have hge2 : (∑ j ∈ Finset.range (n - N₀), w j) * (1 / M') ≤
          ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) / x k := by
        have hbij : ∑ j ∈ Finset.range (n - N₀), w j = ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) := by
          refine Finset.sum_bij (fun j _ => n - 1 - j) ?_ ?_ ?_ ?_
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
          · intro j₁ hj₁ j₂ hj₂ heq; rw [Finset.mem_range] at hj₁ hj₂; omega
          · intro k hk; rw [Finset.mem_Ico] at hk; exact ⟨n - 1 - k, Finset.mem_range.mpr (by omega), by omega⟩
          · intro j hj; rw [Finset.mem_range] at hj; congr 1; omega
        rw [hbij, Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Ico] at hk
        rw [div_eq_mul_one_div (w _)]
        exact mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (hx_pos k) (hN₀ k hk.1).le) (hw_nn _)
      linarith [hε_nn n]
    linarith
  have hmM : m * M = 1 := by
    have h1 : m * M ≤ 1 := by rwa [le_div_iff₀' hm_pos] at hM_le_inv_m
    have h2 : 1 ≤ m * M := by
      have := (div_le_iff₀ hM_pos).mp hinv_M_le_m
      linarith
    linarith
  -- Step 2: Show m = M by contradiction using w 0 > 0 and w 1 > 0
  have hm_eq_M : m = M := by
    by_contra hne
    have hlt : m < M := lt_of_le_of_ne hm_le_M hne
    let δ : ℝ := (M - m) / 3
    have hδ : 0 < δ := by dsimp only [δ]; linarith
    -- For any n with x n close to M, both x (n - 1) and x (n - 2) must be close to m;
    -- and for any n with x (n - 1) close to m, x (n - 2) must be close to M -> contradiction!
    have hgap_inv2 : 0 < 1 / (M - δ) - 1 / M := by
      rw [sub_pos]
      exact one_div_lt_one_div_of_lt (by dsimp only [δ]; linarith) (by linarith)
    let δ₁ : ℝ := min δ (w 0 * (1 / (M - δ) - 1 / M) / 4)
    have hδ₁ : 0 < δ₁ := lt_min hδ (by positivity)
    have hδ₁_le_δ : δ₁ ≤ δ := min_le_left _ _
    have hgap_inv : 0 < 1 / m - 1 / (m + δ₁) := by
      rw [sub_pos]
      exact one_div_lt_one_div_of_lt hm_pos (by linarith)
    let η : ℝ := min (min (w 0) (w 1) * (1 / m - 1 / (m + δ₁)) / 4)
      (w 0 * (1 / (M - δ) - 1 / M) / 4)
    have hη_pos : 0 < η := by
      dsimp only [η]
      refine lt_min ?_ ?_
      · have : 0 < min (w 0) (w 1) := lt_min hw0 hw1
        positivity
      · positivity
    -- Pick m' < m and M' > M close enough so 1/m' - 1/m < η and 1/M - 1/M' < η
    obtain ⟨m', hm'_pos, hm'_lt, hm'_close⟩ : ∃ m' : ℝ, 0 < m' ∧ m' < m ∧ 1 / m' < 1 / m + η := by
      have hcont : ContinuousAt (fun t : ℝ => 1 / t) m :=
        continuousAt_const.div continuousAt_id hm_pos.ne'
      have hev := hcont.tendsto.eventually (gt_mem_nhds (by linarith : 1 / m < 1 / m + η))
      rw [Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨ρ, hρ, hρ_spec⟩
      let m' := m - min (m / 2) (ρ / 2)
      refine ⟨m', by dsimp only [m']; linarith [min_le_left (m / 2) (ρ / 2)],
        by dsimp only [m']; linarith [lt_min (half_pos hm_pos) (half_pos hρ)], ?_⟩
      apply hρ_spec
      rw [Real.dist_eq]
      dsimp only [m']
      have hmin_pos : 0 < min (m / 2) (ρ / 2) := lt_min (half_pos hm_pos) (half_pos hρ)
      rw [show m - min (m / 2) (ρ / 2) - m = -min (m / 2) (ρ / 2) by ring, abs_neg,
          abs_of_pos hmin_pos]
      linarith [min_le_right (m / 2) (ρ / 2)]
    obtain ⟨M', hM'_gt, hM'_close⟩ : ∃ M' : ℝ, M < M' ∧ 1 / M - η < 1 / M' := by
      have hcont : ContinuousAt (fun t : ℝ => 1 / t) M :=
        continuousAt_const.div continuousAt_id hM_pos.ne'
      have hev := hcont.tendsto.eventually (lt_mem_nhds (by linarith : 1 / M - η < 1 / M))
      rw [Metric.eventually_nhds_iff] at hev
      rcases hev with ⟨ρ, hρ, hρ_spec⟩
      refine ⟨M + ρ / 2, by linarith, ?_⟩
      apply hρ_spec
      rw [Real.dist_eq, show M + ρ / 2 - M = ρ / 2 by ring, abs_of_pos (half_pos hρ)]
      linarith
    have hM'_pos : 0 < M' := lt_trans hM_pos hM'_gt
    have hev_m' : ∀ᶠ k in atTop, m' < x k := eventually_lt_of_lt_liminf hm'_lt hbdd_below
    have hev_M' : ∀ᶠ k in atTop, x k < M' := eventually_lt_of_limsup_lt hM'_gt hbdd_above
    rw [eventually_atTop] at hev_m' hev_M'
    rcases hev_m' with ⟨N₁, hN₁⟩
    rcases hev_M' with ⟨N₂, hN₂⟩
    let N₀ := max N₁ N₂
    have htail_lim : Tendsto (fun n : ℕ => ∑ j ∈ Finset.Ico (n - N₀) n, w j) atTop (nhds 0) := by
      have hpart := hw_sum.tendsto_sum_nat
      have h1 : Tendsto (fun n : ℕ => (∑ j ∈ Finset.range n, w j) - ∑ j ∈ Finset.range (n - N₀), w j)
          atTop (nhds (1 - 1)) := hpart.sub (hpart.comp (tendsto_sub_atTop_nat N₀))
      rw [sub_self] at h1
      refine h1.congr' ?_
      filter_upwards [eventually_ge_atTop N₀] with n hn
      rw [Finset.sum_Ico_eq_sub _ (Nat.sub_le n N₀)]
    have htail_full : Tendsto (fun n : ℕ => 1 - ∑ j ∈ Finset.range (n - 1 - N₀), w j)
        atTop (nhds 0) := by
      have h1 := tendsto_const_nhds (x := (1 : ℝ)) |>.sub
        (hw_sum.tendsto_sum_nat.comp (tendsto_sub_atTop_nat (N₀ + 1)))
      rw [sub_self] at h1
      refine h1.congr fun n => ?_
      dsimp only [Function.comp_apply]
      rw [Nat.sub_sub, add_comm 1 N₀]
    have hcomb1_lim : Tendsto (fun n : ℕ => ε n + K * ∑ j ∈ Finset.Ico (n - N₀) n, w j)
        atTop (nhds 0) := by
      simpa using hε_lim.add (htail_lim.const_mul K)
    have hcomb1 : ∀ᶠ n in atTop, ε n + K * ∑ j ∈ Finset.Ico (n - N₀) n, w j < η :=
      hcomb1_lim.eventually (gt_mem_nhds hη_pos)
    have hcomb2_lim : Tendsto (fun n : ℕ => (1 - ∑ j ∈ Finset.range (n - 1 - N₀), w j) * (1 / M'))
        atTop (nhds 0) := by
      simpa using htail_full.mul_const (1 / M')
    have hcomb2 : ∀ᶠ n in atTop, (1 - ∑ j ∈ Finset.range (n - 1 - N₀), w j) * (1 / M') < η :=
      hcomb2_lim.eventually (gt_mem_nhds hη_pos)
    have hfreq : ∃ᶠ n in atTop, M - η < x n := frequently_lt_of_lt_limsup hcobdd_above (by linarith)
    have hgood : ∃ᶠ n in atTop,
        N₀ + 3 ≤ n ∧
        ε n + K * ∑ j ∈ Finset.Ico (n - N₀) n, w j < η ∧
        (1 - ∑ j ∈ Finset.range (n - 1 - N₀), w j) * (1 / M') < η ∧
        M - η < x n :=
      hfreq.and_eventually (eventually_ge_atTop (N₀ + 3) |>.and (hcomb1.and hcomb2))
        |>.mono fun n ⟨h4, h1, h2, h3⟩ => ⟨h1, h2, h3, h4⟩
    obtain ⟨n, hn_ge, hsmall1, hsmall2, hxn_big⟩ := hgood.exists
    -- Helper: from x n > M - η, deduce x (n - 1) < m + δ₁ and x (n - 2) < m + δ₁
    have hbound_n : ∀ j ∈ ({0, 1} : Finset ℕ), x (n - 1 - j) < m + δ₁ := by
      intro j hj
      have hj_le : j ≤ 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        omega
      by_contra hge
      push Not at hge
      have hidx_mem : n - 1 - j ∈ Finset.Ico N₀ n := by
        rw [Finset.mem_Ico]; omega
      have hsplit : ∑ k ∈ Finset.range n, w (n - 1 - k) / x k =
          (∑ k ∈ Finset.range N₀, w (n - 1 - k) / x k) +
          ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) / x k :=
        (Finset.sum_range_add_sum_Ico _ (by omega : N₀ ≤ n)).symm
      have hpart1 : ∑ k ∈ Finset.range N₀, w (n - 1 - k) / x k ≤
          K * ∑ i ∈ Finset.Ico (n - N₀) n, w i := by
        have hle1 : ∑ k ∈ Finset.range N₀, w (n - 1 - k) / x k ≤
            ∑ k ∈ Finset.range N₀, K * w (n - 1 - k) := by
          refine Finset.sum_le_sum fun k _ => ?_
          rw [div_le_iff₀ (hx_pos k)]
          have : 1 ≤ K * x k := by
            have := mul_le_mul_of_nonneg_left (hx_lo k) (by linarith : 0 ≤ K)
            rwa [mul_one_div_cancel (by linarith : K ≠ 0)] at this
          nlinarith [hw_nn (n - 1 - k)]
        rw [← Finset.mul_sum] at hle1
        have hbij : ∑ k ∈ Finset.range N₀, w (n - 1 - k) = ∑ i ∈ Finset.Ico (n - N₀) n, w i := by
          refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
          · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
          · intro i hi; rw [Finset.mem_Ico] at hi; exact ⟨n - 1 - i, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rwa [hbij] at hle1
      have hpart2 : ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) / x k ≤
          1 / m' - w j * (1 / m' - 1 / (m + δ₁)) := by
        have hterm_le : ∀ k ∈ Finset.Ico N₀ n,
            w (n - 1 - k) / x k ≤ w (n - 1 - k) * (1 / m') -
              if k = n - 1 - j then w j * (1 / m' - 1 / (m + δ₁)) else 0 := by
          intro k hk
          rw [Finset.mem_Ico] at hk
          by_cases hkj : k = n - 1 - j
          · subst hkj
            simp only [↓reduceIte]
            have hsub : n - 1 - (n - 1 - j) = j := by omega
            rw [hsub]
            have hinv_le : 1 / x (n - 1 - j) ≤ 1 / (m + δ₁) :=
              one_div_le_one_div_of_le (by linarith) hge
            rw [div_eq_mul_one_div]
            have := mul_le_mul_of_nonneg_left hinv_le (hw_nn j)
            linarith
          · simp only [hkj, ↓reduceIte, sub_zero]
            rw [div_eq_mul_one_div]
            exact mul_le_mul_of_nonneg_left
              (one_div_le_one_div_of_le hm'_pos (hN₁ k (le_trans (le_max_left _ _) hk.1)).le)
              (hw_nn _)
        have hsum_le := Finset.sum_le_sum hterm_le
        rw [Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_ite_eq' _ _ _,
            if_pos hidx_mem] at hsum_le
        have hsum_w_le1 : ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) ≤ 1 := by
          have hbij : ∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k) = ∑ i ∈ Finset.range (n - N₀), w i := by
            refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
            · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
            · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
            · intro i hi; rw [Finset.mem_range] at hi; exact ⟨n - 1 - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
            · intro _ _; rfl
          rw [hbij]
          exact hw_sum.summable.sum_le_tsum (Finset.range (n - N₀)) (fun i _ => hw_nn i) |>.trans_eq hw_sum.tsum_eq
        have : (∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k)) * (1 / m') ≤ 1 / m' := by
          calc (∑ k ∈ Finset.Ico N₀ n, w (n - 1 - k)) * (1 / m')
              ≤ 1 * (1 / m') := mul_le_mul_of_nonneg_right hsum_w_le1 (by positivity)
            _ = 1 / m' := one_mul _
        linarith
      have hM_eq : M = 1 / m := by rw [eq_div_iff hm_pos.ne', mul_comm, hmM]
      have hwj_ge : min (w 0) (w 1) ≤ w j := by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hj
        rcases hj with rfl | rfl
        · exact min_le_left _ _
        · exact min_le_right _ _
      have hη_le : η ≤ min (w 0) (w 1) * (1 / m - 1 / (m + δ₁)) / 4 := min_le_left _ _
      have hdiff_ge : w j * (1 / m' - 1 / (m + δ₁)) ≥
          min (w 0) (w 1) * (1 / m - 1 / (m + δ₁)) := by
        have h1 : 1 / m - 1 / (m + δ₁) ≤ 1 / m' - 1 / (m + δ₁) := by
          have : 1 / m < 1 / m' := one_div_lt_one_div_of_lt hm'_pos hm'_lt
          linarith
        have h2 : 0 ≤ 1 / m - 1 / (m + δ₁) := hgap_inv.le
        have h3 : 0 ≤ min (w 0) (w 1) := (lt_min hw0 hw1).le
        calc min (w 0) (w 1) * (1 / m - 1 / (m + δ₁))
            ≤ w j * (1 / m - 1 / (m + δ₁)) := mul_le_mul_of_nonneg_right hwj_ge h2
          _ ≤ w j * (1 / m' - 1 / (m + δ₁)) := mul_le_mul_of_nonneg_left h1 (hw_nn j)
      have hxn_eq := hx_rec n
      rw [hsplit] at hxn_eq
      linarith
    have hx_n1 : x (n - 1) < m + δ₁ := hbound_n 0 (by simp)
    have hx_n2 : x (n - 2) < m + δ₁ := by
      have := hbound_n 1 (by simp)
      rwa [show n - 1 - 1 = n - 2 by omega] at this
    -- Now use x (n - 1) ≥ w 0 / x (n - 2) + ∑_{k ∈ [N₀, n-2)} w (n-2-k) / M'
    have hxn2_le : x (n - 2) ≤ M - δ := by
      have : m + δ₁ ≤ M - δ := by dsimp only [δ] at hδ₁_le_δ ⊢; linarith
      linarith
    have hxn1_ge : m + δ₁ < x (n - 1) := by
      rw [hx_rec (n - 1)]
      have hsplit : ∑ k ∈ Finset.range (n - 1), w (n - 1 - 1 - k) / x k =
          (∑ k ∈ Finset.range N₀, w (n - 1 - 1 - k) / x k) +
          ∑ k ∈ Finset.Ico N₀ (n - 1), w (n - 1 - 1 - k) / x k :=
        (Finset.sum_range_add_sum_Ico _ (by omega : N₀ ≤ n - 1)).symm
      rw [hsplit]
      have hnn1 : 0 ≤ ∑ k ∈ Finset.range N₀, w (n - 1 - 1 - k) / x k :=
        Finset.sum_nonneg fun k _ => div_nonneg (hw_nn _) (hx_pos k).le
      have hmem2 : n - 2 ∈ Finset.Ico N₀ (n - 1) := by rw [Finset.mem_Ico]; omega
      have hterm_ge : ∀ k ∈ Finset.Ico N₀ (n - 1),
          w (n - 1 - 1 - k) * (1 / M') +
            (if k = n - 2 then w 0 * (1 / (M - δ) - 1 / M') else 0) ≤
            w (n - 1 - 1 - k) / x k := by
        intro k hk
        rw [Finset.mem_Ico] at hk
        by_cases hkn2 : k = n - 2
        · subst hkn2
          simp only [↓reduceIte]
          have hsub : n - 1 - 1 - (n - 2) = 0 := by omega
          rw [hsub, div_eq_mul_one_div (w 0)]
          have hinv : 1 / (M - δ) ≤ 1 / x (n - 2) :=
            one_div_le_one_div_of_le (hx_pos _) hxn2_le
          have := mul_le_mul_of_nonneg_left hinv (hw_nn 0)
          linarith
        · simp only [hkn2, ↓reduceIte, add_zero]
          rw [div_eq_mul_one_div (w _)]
          exact mul_le_mul_of_nonneg_left
            (one_div_le_one_div_of_le (hx_pos k) (hN₂ k (le_trans (le_max_right _ _) hk.1)).le)
            (hw_nn _)
      have hsum_ge := Finset.sum_le_sum hterm_ge
      rw [Finset.sum_add_distrib, ← Finset.sum_mul, Finset.sum_ite_eq' _ _ _,
          if_pos hmem2] at hsum_ge
      have hbij : ∑ k ∈ Finset.Ico N₀ (n - 1), w (n - 1 - 1 - k) =
          ∑ i ∈ Finset.range (n - 1 - N₀), w i := by
        refine Finset.sum_bij (fun k _ => n - 1 - 1 - k) ?_ ?_ ?_ ?_
        · intro k hk; rw [Finset.mem_Ico] at hk; rw [Finset.mem_range]; omega
        · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_Ico] at hk₁ hk₂; omega
        · intro i hi; rw [Finset.mem_range] at hi; exact ⟨n - 2 - i, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro _ _; rfl
      rw [hbij] at hsum_ge
      have hm_eq : m = 1 / M := by rw [eq_div_iff hM_pos.ne', hmM]
      have hη_le : η ≤ w 0 * (1 / (M - δ) - 1 / M) / 4 := min_le_right _ _
      have hdiff_ge : w 0 * (1 / (M - δ) - 1 / M) ≤ w 0 * (1 / (M - δ) - 1 / M') := by
        have : 1 / M' < 1 / M := one_div_lt_one_div_of_lt hM_pos hM'_gt
        nlinarith [hw0]
      have h1 : 1 / M' - η < (∑ i ∈ Finset.range (n - 1 - N₀), w i) * (1 / M') := by linarith
      have hδ₁_le : δ₁ ≤ w 0 * (1 / (M - δ) - 1 / M) / 4 := min_le_right _ _
      linarith [hε_nn (n - 1)]
    linarith
  have hm1 : m = 1 := by
    rw [← hm_eq_M] at hmM
    nlinarith
  have hM1 : M = 1 := by rw [← hm_eq_M, hm1]
  exact tendsto_of_le_liminf_of_limsup_le (by change 1 ≤ m; rw [hm1]) (by change M ≤ 1; rw [hM1])
    hbdd_above hbdd_below

private lemma tendsto_affine_contraction {α c L_a : ℝ} (hα0 : 0 < α) (hα1 : α < 1)
    {a b : ℕ → ℝ} (hb : ∀ n, b (n + 1) = c * a n - α * b n)
    (ha : Tendsto a atTop (nhds L_a)) :
    Tendsto b atTop (nhds (c * L_a / (1 + α))) := by
  let L_b : ℝ := c * L_a / (1 + α)
  have h1α : 0 < 1 + α := by linarith
  have hfix : L_b = c * L_a - α * L_b := by
    dsimp only [L_b]
    field_simp [h1α.ne']
    ring
  let d : ℕ → ℝ := fun n => b n - L_b
  let e : ℕ → ℝ := fun n => c * (a n - L_a)
  have hd_rec : ∀ n, d (n + 1) = e n - α * d n := fun n => by
    dsimp only [d, e]
    rw [hb n]
    linarith
  have he_lim : Tendsto e atTop (nhds 0) := by
    have : Tendsto (fun n => c * (a n - L_a)) atTop (nhds (c * (L_a - L_a))) :=
      (ha.sub tendsto_const_nhds).const_mul c
    simpa [sub_self, mul_zero] using this
  have hd_lim : Tendsto d atTop (nhds 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hε' : 0 < ε * (1 - α) / 2 := by
      have : 0 < 1 - α := by linarith
      positivity
    rw [Metric.tendsto_atTop] at he_lim
    obtain ⟨N₁, hN₁⟩ := he_lim (ε * (1 - α) / 2) hε'
    have hbound : ∀ k : ℕ, |d (N₁ + k)| ≤ α ^ k * |d N₁| + ε / 2 := by
      intro k
      induction k with
      | zero =>
        simp only [add_zero, pow_zero, one_mul]
        linarith
      | succ k ih =>
        rw [show N₁ + (k + 1) = (N₁ + k) + 1 by omega, hd_rec]
        have hek : |e (N₁ + k)| < ε * (1 - α) / 2 := by
          have := hN₁ (N₁ + k) (by omega)
          rwa [Real.dist_eq, sub_zero] at this
        have htri : |e (N₁ + k) - α * d (N₁ + k)| ≤ |e (N₁ + k)| + α * |d (N₁ + k)| := by
          calc |e (N₁ + k) - α * d (N₁ + k)|
              ≤ |e (N₁ + k)| + |α * d (N₁ + k)| := abs_sub _ _
            _ = |e (N₁ + k)| + α * |d (N₁ + k)| := by rw [abs_mul α, abs_of_pos hα0]
        rw [pow_succ']
        nlinarith [hα0]
    have hpow_lim : Tendsto (fun k : ℕ => α ^ k * |d N₁|) atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hα0.le hα1).mul_const |d N₁|
    obtain ⟨N₂, hN₂⟩ := (Metric.tendsto_atTop.mp hpow_lim) (ε / 2) (half_pos hε)
    refine ⟨N₁ + N₂, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    have h1 := hbound (n - N₁)
    rw [Nat.add_sub_of_le (by omega : N₁ ≤ n)] at h1
    have h2 := hN₂ (n - N₁) (by omega)
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at h2
    linarith
  have : Tendsto (fun n => d n + L_b) atTop (nhds (0 + L_b)) := hd_lim.add tendsto_const_nhds
  simpa [d] using this

private lemma q_comp_bounds {α β : ℝ} (hα0 : 0 < α) (hβ0 : 0 < β) (hβ1 : β < 1) (n : ℕ) :
    let c := 1 + α - β
    let r := c / (1 + α)
    let q_hom := imp c α (n + 1) ^ 2 - 2 * α * (1 - β) * imp c α (n + 1) * imp c α n + α ^ 2 * imp c α n ^ 2
    let q_fix := imp c α (n + 1) ^ 2 - 2 * α * r * imp c α (n + 1) * imp c α n + α ^ 2 * imp c α n ^ 2
    (β / (1 + r)) * q_fix ≤ q_hom ∧ q_hom ≤ ((2 - β) / (1 - r)) * q_fix := by
  intro c r q_hom q_fix
  have h1α : 0 < 1 + α := by linarith
  have hr0 : 0 < r := div_pos (by dsimp only [c]; linarith) h1α
  have hr1 : r < 1 := (div_lt_one h1α).mpr (by dsimp only [c]; linarith)
  set u := imp c α (n + 1)
  set v := α * imp c α n
  have hhom_eq : q_hom = u ^ 2 - 2 * (1 - β) * u * v + v ^ 2 := by
    dsimp only [q_hom, u, v]; ring
  have hfix_eq : q_fix = u ^ 2 - 2 * r * u * v + v ^ 2 := by
    dsimp only [q_fix, u, v]; ring
  have huv : 2 * |u * v| ≤ u ^ 2 + v ^ 2 := by
    nlinarith [sq_nonneg (|u| - |v|), abs_mul u v, sq_abs u, sq_abs v]
  have hhom_lo : β * (u ^ 2 + v ^ 2) ≤ q_hom := by
    rw [hhom_eq]
    have h1 : -(1 - β) * (u ^ 2 + v ^ 2) ≤ -2 * (1 - β) * u * v := by
      have h1β : 0 < 1 - β := by linarith
      nlinarith [neg_abs_le (u * v), le_abs_self (u * v)]
    linarith
  have hhom_hi : q_hom ≤ (2 - β) * (u ^ 2 + v ^ 2) := by
    rw [hhom_eq]
    have h1 : -2 * (1 - β) * u * v ≤ (1 - β) * (u ^ 2 + v ^ 2) := by
      have h1β : 0 < 1 - β := by linarith
      nlinarith [neg_abs_le (u * v), le_abs_self (u * v)]
    linarith
  have hfix_lo : (1 - r) * (u ^ 2 + v ^ 2) ≤ q_fix := by
    rw [hfix_eq]
    nlinarith [neg_abs_le (u * v), le_abs_self (u * v)]
  have hfix_hi : q_fix ≤ (1 + r) * (u ^ 2 + v ^ 2) := by
    rw [hfix_eq]
    nlinarith [neg_abs_le (u * v), le_abs_self (u * v)]
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : 0 < 1 + r)]
    nlinarith
  · rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < 1 - r)]
    nlinarith

theorem OMA.solution : type_of% @OMA.S_mo_360318.main := by
  intro α β L a b hα0 hα1 hβ0 hβ1 hL0 ha0 hab ha01 ha hb
  dsimp only
  let c : ℝ := 1 + α - β
  let r : ℝ := c / (1 + α)
  let S : ℝ := 1 / ((1 - α ^ 2) * (1 - r ^ 2))
  let s : ℝ := Real.sqrt (L / ((1 - α ^ 2) * (1 - r ^ 2)))
  have h1α : 0 < 1 + α := by linarith
  have hc0 : 0 < c := by dsimp only [c]; linarith
  have hr0 : 0 < r := div_pos hc0 h1α
  have hr1 : r < 1 := (div_lt_one h1α).mpr (by dsimp only [c]; linarith)
  have hS_pos : 0 < S := by
    dsimp only [S]
    have : 0 < 1 - α ^ 2 := by nlinarith
    have : 0 < 1 - r ^ 2 := by nlinarith
    positivity
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (by
    have : 0 < 1 - α ^ 2 := by nlinarith
    have : 0 < 1 - r ^ 2 := by nlinarith
    positivity)
  have hs_sq : s ^ 2 = L * S := by
    dsimp only [s, S]
    rw [Real.sq_sqrt (by
      have : 0 < 1 - α ^ 2 := by nlinarith
      have : 0 < 1 - r ^ 2 := by nlinarith
      positivity)]
    ring
  have hconv := conv_formula ha hb hab ha01
  have hfix := fixed_conv_identity hα0 hα1 hβ0 hβ1
  have hhasSum := hasSum_imp_sq hα0 hα1 hβ0 hβ1
  let w : ℕ → ℝ := fun k => imp c α (k + 1) ^ 2 / S
  have hw_sum : HasSum w 1 := by
    have := hhasSum.div_const S
    rwa [div_self hS_pos.ne'] at this
  have hw0 : 0 < w 0 := by
    dsimp only [w]
    rw [imp_one, one_pow]
    positivity
  have hw1 : 0 < w 1 := by
    dsimp only [w]
    rw [imp_two]
    positivity
  have hw_nn : ∀ j, 0 ≤ w j := fun j => by dsimp only [w]; positivity
  let q_hom : ℕ → ℝ := fun n =>
    imp c α (n + 1) ^ 2 - 2 * α * (1 - β) * imp c α (n + 1) * imp c α n + α ^ 2 * imp c α n ^ 2
  let q_fix : ℕ → ℝ := fun n =>
    imp c α (n + 1) ^ 2 - 2 * α * r * imp c α (n + 1) * imp c α n + α ^ 2 * imp c α n ^ 2
  have hq_comp : ∀ n : ℕ,
      (β / (1 + r)) * q_fix n ≤ q_hom n ∧ q_hom n ≤ ((2 - β) / (1 - r)) * q_fix n :=
    fun n => q_comp_bounds hα0 hβ0 hβ1 n
  let K : ℝ := max (max ((a 0 / s) * ((2 - β) / (1 - r))) ((s / a 0) * ((1 + r) / β))) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have hK_hi : (a 0 / s) * ((2 - β) / (1 - r)) ≤ K := le_trans (le_max_left _ _) (le_max_left _ _)
  have hK_lo : 1 / K ≤ (a 0 / s) * (β / (1 + r)) := by
    have h1 : (s / a 0) * ((1 + r) / β) ≤ K := le_trans (le_max_right _ _) (le_max_left _ _)
    have hpos : 0 < (a 0 / s) * (β / (1 + r)) := by positivity
    rw [div_le_iff₀ (by linarith : 0 < K)]
    have hprod : ((a 0 / s) * (β / (1 + r))) * ((s / a 0) * ((1 + r) / β)) = 1 := by
      field_simp [ha0.ne', hs_pos.ne', hβ0.ne', (by linarith : 1 + r ≠ 0)]
    nlinarith
  let x : ℕ → ℝ := fun n => a (n + 1) / s
  let ε : ℕ → ℝ := fun n => (a 0 / s) * q_hom n
  have hε_bounds : ∀ n, 1 / K * q_fix n ≤ ε n ∧ ε n ≤ K * q_fix n := fun n => by
    have hq_nn : 0 ≤ q_fix n := by
      have hly := lyap_nonneg hα0 hβ0 hβ1 (imp c α (n + 1)) (imp c α n)
      have hcr : c = (1 + α) * r := by dsimp only [r]; field_simp [h1α.ne']
      have hEq : (1 + α) * q_fix n = lyap c α (imp c α (n + 1)) (imp c α n) := by
        dsimp only [q_fix]; unfold lyap; rw [hcr]; ring
      exact (mul_nonneg_iff_of_pos_left h1α).mp (hEq.symm ▸ hly)
    constructor
    · calc 1 / K * q_fix n ≤ ((a 0 / s) * (β / (1 + r))) * q_fix n :=
            mul_le_mul_of_nonneg_right hK_lo hq_nn
        _ = (a 0 / s) * ((β / (1 + r)) * q_fix n) := by ring
        _ ≤ (a 0 / s) * q_hom n := mul_le_mul_of_nonneg_left (hq_comp n).1 (by positivity)
    · calc (a 0 / s) * q_hom n ≤ (a 0 / s) * (((2 - β) / (1 - r)) * q_fix n) :=
            mul_le_mul_of_nonneg_left (hq_comp n).2 (by positivity)
        _ = ((a 0 / s) * ((2 - β) / (1 - r))) * q_fix n := by ring
        _ ≤ K * q_fix n := mul_le_mul_of_nonneg_right hK_hi hq_nn
  have hx_rec : ∀ n, x n = ε n + ∑ k ∈ Finset.range n, w (n - 1 - k) / x k := fun n => by
    dsimp only [x, ε, w, q_hom]
    rw [(hconv n).1, add_div, Finset.sum_div]
    have hterm1 : a 0 * (imp c α (n + 1) ^ 2 - 2 * α * (1 - β) * imp c α (n + 1) * imp c α n +
        α ^ 2 * imp c α n ^ 2) / s =
        a 0 / s * (imp c α (n + 1) ^ 2 - 2 * α * (1 - β) * imp c α (n + 1) * imp c α n +
        α ^ 2 * imp c α n ^ 2) := mul_div_right_comm _ _ _
    rw [hterm1]
    congr 1
    refine Finset.sum_congr rfl fun k hk => ?_
    rw [Finset.mem_range] at hk
    have hsub : n - 1 - k + 1 = n - k := by omega
    rw [hsub]
    have hLS : L / s = s / S := by
      rw [div_eq_div_iff hs_pos.ne' hS_pos.ne', ← hs_sq]
      ring
    calc imp c α (n - k) ^ 2 * (L / a (k + 1)) / s
        = imp c α (n - k) ^ 2 * (L / s) / a (k + 1) := by ring
      _ = imp c α (n - k) ^ 2 * (s / S) / a (k + 1) := by rw [hLS]
      _ = imp c α (n - k) ^ 2 / S / (a (k + 1) / s) := by
          field_simp [hs_pos.ne', hS_pos.ne']
  have hsum_w_eq : ∀ n, q_fix n + ∑ k ∈ Finset.range n, w (n - 1 - k) = 1 := fun n => by
    have hbij : ∑ k ∈ Finset.range n, w (n - 1 - k) = ∑ j ∈ Finset.range n, w j := by
      refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
      · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
      · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
      · intro j hj; rw [Finset.mem_range] at hj; exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
      · intro _ _; rfl
    rw [hbij]
    dsimp only [w]
    rw [← Finset.sum_div]
    exact hfix n
  have hx_bounds : ∀ n, 1 / K ≤ x n ∧ x n ≤ K := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      rw [hx_rec n]
      have hlo_sum : (∑ k ∈ Finset.range n, w (n - 1 - k)) * (1 / K) ≤
          ∑ k ∈ Finset.range n, w (n - 1 - k) / x k := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hxk := ih k hk
        rw [div_eq_mul_one_div (w _)]
        exact mul_le_mul_of_nonneg_left
          (one_div_le_one_div_of_le (lt_of_lt_of_le (by positivity) hxk.1) hxk.2) (hw_nn _)
      have hhi_sum : ∑ k ∈ Finset.range n, w (n - 1 - k) / x k ≤
          (∑ k ∈ Finset.range n, w (n - 1 - k)) * K := by
        rw [Finset.sum_mul]
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_range] at hk
        have hxk := ih k hk
        rw [div_eq_mul_one_div]
        have hinv : 1 / x k ≤ K := by
          rw [div_le_iff₀ (lt_of_lt_of_le (by positivity) hxk.1)]
          have := mul_le_mul_of_nonneg_left hxk.1 (by linarith : 0 ≤ K)
          rwa [mul_one_div_cancel (by linarith : K ≠ 0)] at this
        exact mul_le_mul_of_nonneg_left hinv (hw_nn _)
      have h1 := hsum_w_eq n
      have hεb := hε_bounds n
      constructor
      · have hcomb : 1 / K * q_fix n + (∑ k ∈ Finset.range n, w (n - 1 - k)) * (1 / K) = 1 / K := by
          linear_combination (1 / K) * h1
        linarith
      · have hcomb : K * q_fix n + (∑ k ∈ Finset.range n, w (n - 1 - k)) * K = K := by
          linear_combination K * h1
        linarith
  have hε_nn : ∀ n, 0 ≤ ε n := fun n => by
    have := (hε_bounds n).1
    have hq_nn : 0 ≤ q_fix n := by
      have hsum_le : ∑ k ∈ Finset.range n, w (n - 1 - k) ≤ 1 := by
        have hbij : ∑ k ∈ Finset.range n, w (n - 1 - k) = ∑ j ∈ Finset.range n, w j := by
          refine Finset.sum_bij (fun k _ => n - 1 - k) ?_ ?_ ?_ ?_
          · intro k hk; rw [Finset.mem_range] at hk ⊢; omega
          · intro k₁ hk₁ k₂ hk₂ heq; rw [Finset.mem_range] at hk₁ hk₂; omega
          · intro j hj; rw [Finset.mem_range] at hj; exact ⟨n - 1 - j, Finset.mem_range.mpr (by omega), by omega⟩
          · intro _ _; rfl
        rw [hbij]
        exact hw_sum.summable.sum_le_tsum (Finset.range n) (fun j _ => hw_nn j) |>.trans_eq hw_sum.tsum_eq
      linarith [hsum_w_eq n]
    nlinarith [show (0 : ℝ) < 1 / K by positivity]
  have hε_lim : Tendsto ε atTop (nhds 0) := by
    have hqfix_lim : Tendsto q_fix atTop (nhds 0) := by
      have h1 : Tendsto (fun n : ℕ => 1 - ∑ j ∈ Finset.range n, w j) atTop (nhds (1 - 1)) :=
        tendsto_const_nhds.sub hw_sum.tendsto_sum_nat
      rw [sub_self] at h1
      refine h1.congr fun n => ?_
      have h : q_fix n + (∑ k ∈ Finset.range n, imp c α (k + 1) ^ 2) / S = 1 := hfix n
      dsimp only [w]
      rw [← Finset.sum_div]
      linarith
    exact squeeze_zero hε_nn (fun n => (hε_bounds n).2)
      (by simpa using hqfix_lim.const_mul K)
  have hx_lim : Tendsto x atTop (nhds 1) :=
    conv_limit_eq_one hK1 hw0 hw1 hw_nn hw_sum hε_nn hε_lim
      (fun n => (hx_bounds n).1) (fun n => (hx_bounds n).2) hx_rec
  have ha_lim_shift : Tendsto (fun n : ℕ => a (n + 1)) atTop (nhds s) := by
    have h1 := hx_lim.mul_const s
    rw [one_mul] at h1
    refine h1.congr fun n => ?_
    dsimp only [x]
    exact div_mul_cancel₀ _ hs_pos.ne'
  have ha_lim : Tendsto a atTop (nhds s) := (tendsto_add_atTop_iff_nat 1).mp ha_lim_shift
  have hb_lim : Tendsto b atTop (nhds (r * s)) := by
    have h1 := tendsto_affine_contraction hα0 hα1 hb ha_lim
    have hEq : c * s / (1 + α) = r * s := by dsimp only [r]; ring
    rwa [hEq] at h1
  have hb_lim_shift : Tendsto (fun n : ℕ => b (n + 1)) atTop (nhds (r * s)) :=
    (tendsto_add_atTop_iff_nat 1).mpr hb_lim
  exact ha_lim_shift.prodMk_nhds hb_lim_shift
