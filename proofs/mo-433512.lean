import OMAStatements.S_mo_433512
import Mathlib

open Filter Topology

namespace MO433512Aux

theorem inv_pow_lim (b : ℝ) (hb : 1 < b) : Tendsto (fun s : ℝ => 1 / b ^ s) atTop (𝓝 0) := by
  have := (tendsto_rpow_atTop_of_base_gt_one _ hb).inv_tendsto_atTop
  simp only [one_div]
  exact this

theorem term_lim (n : ℕ) :
    Tendsto (fun s : ℝ => 1 / ((n:ℝ) + 1) ^ s) atTop (𝓝 (if n = 0 then 1 else 0)) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · rw [if_neg (by omega)]
    have hb : 1 < (n:ℝ) + 1 := by
      have : (1:ℝ) ≤ n := by exact_mod_cast hn
      linarith
    exact inv_pow_lim _ hb

theorem summable_bound : Summable (fun n : ℕ => 1 / ((n:ℝ) + 1) ^ (2:ℝ)) := by
  have := (summable_nat_add_iff 1).mpr (Real.summable_one_div_nat_rpow.mpr one_lt_two)
  simpa using this

theorem tsum_lim : Tendsto (fun s : ℝ => ∑' n : ℕ, 1 / ((n:ℝ) + 1) ^ s) atTop (𝓝 1) := by
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun (s : ℝ) (n : ℕ) => 1 / ((n:ℝ) + 1) ^ s)
    (g := fun n : ℕ => if n = 0 then (1:ℝ) else 0)
    summable_bound term_lim ?_
  · rw [tsum_ite_eq] at h
    exact h
  · filter_upwards [eventually_ge_atTop (2:ℝ)] with s hs n
    have hn : (0:ℝ) ≤ n := Nat.cast_nonneg n
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    apply one_div_le_one_div_of_le (by positivity)
    exact Real.rpow_le_rpow_of_exponent_le (by linarith) hs

theorem zeta_re (s : ℝ) (hs : 1 < s) :
    (riemannZeta (s:ℂ)).re = ∑' n : ℕ, 1 / ((n:ℝ) + 1) ^ s := by
  rw [zeta_eq_tsum_one_div_nat_add_one_cpow (by simpa using hs)]
  have : ∀ n : ℕ, 1 / ((n:ℂ) + 1) ^ (s:ℂ) = ((1 / ((n:ℝ) + 1) ^ s : ℝ) : ℂ) := by
    intro n
    rw [Complex.ofReal_div, Complex.ofReal_one, Complex.ofReal_cpow (by positivity)]
    push_cast
    rfl
  simp_rw [this]
  rw [← Complex.ofReal_tsum, Complex.ofReal_re]

theorem zeta_lim : Tendsto (fun s : ℝ => (riemannZeta (s:ℂ)).re) atTop (𝓝 1) := by
  refine tsum_lim.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ)] with s hs
  exact (zeta_re s hs).symm

theorem q_lim (i q : ℕ) (hq : 1 ≤ q) (hqi : q ≤ i) (hi : 2 ≤ i) :
    Tendsto (fun s : ℝ => (1 - (q:ℝ) ^ (s / 2)) ^ 2 / (i:ℝ) ^ s) atTop
      (𝓝 (if q = i then 1 else 0)) := by
  have hq0 : (0:ℝ) < q := by exact_mod_cast hq
  have hi0 : (0:ℝ) < i := by exact_mod_cast (lt_of_lt_of_le hq hqi)
  have hi1 : (1:ℝ) < i := by exact_mod_cast hi
  have key : ∀ s : ℝ, (1 - (q:ℝ) ^ (s / 2)) ^ 2 / (i:ℝ) ^ s =
      (1 / (i:ℝ) ^ (s / 2) - ((q:ℝ) / i) ^ (s / 2)) ^ 2 := by
    intro s
    have h1 : (i:ℝ) ^ s = ((i:ℝ) ^ (s / 2)) ^ 2 := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hi0.le]
      norm_num
    have h2 : ((q:ℝ) / i) ^ (s / 2) = (q:ℝ) ^ (s / 2) / (i:ℝ) ^ (s / 2) :=
      Real.div_rpow hq0.le hi0.le _
    have h3 : (i:ℝ) ^ (s / 2) ≠ 0 := (Real.rpow_pos_of_pos hi0 _).ne'
    rw [h1, h2]
    field_simp
  simp_rw [key]
  have hhalf : Tendsto (fun s : ℝ => s / 2) atTop atTop :=
    tendsto_id.atTop_div_const (by norm_num)
  have hA : Tendsto (fun s : ℝ => 1 / (i:ℝ) ^ (s / 2)) atTop (𝓝 0) :=
    (inv_pow_lim _ hi1).comp hhalf
  by_cases hqe : q = i
  · subst hqe
    rw [if_pos rfl]
    have hB : Tendsto (fun s : ℝ => ((q:ℝ) / q) ^ (s / 2)) atTop (𝓝 1) := by
      rw [div_self hq0.ne']
      simp
    have := (hA.sub hB).pow 2
    simp only [one_div] at this ⊢
    norm_num at this
    exact this
  · rw [if_neg hqe]
    have hlt : (q:ℝ) / i < 1 := by
      rw [div_lt_one hi0]
      exact_mod_cast lt_of_le_of_ne hqi hqe
    have hB : Tendsto (fun s : ℝ => ((q:ℝ) / i) ^ (s / 2)) atTop (𝓝 0) :=
      (tendsto_rpow_atTop_of_base_lt_one _ (by linarith [div_pos hq0 hi0]) hlt).comp hhalf
    have := (hA.sub hB).pow 2
    simp only [one_div] at this ⊢
    norm_num at this
    exact this

theorem e_lim (i : ℕ) (hi : 2 ≤ i) :
    Tendsto (fun s : ℝ => 1 / (i:ℝ) ^ s * OMA.S_mo_433512.e s i) atTop
      (𝓝 (if i.Prime then 1 else 0)) := by
  have heq : ∀ s : ℝ, 1 / (i:ℝ) ^ s * OMA.S_mo_433512.e s i =
      ∑ q ∈ i.primeFactors, (1 - (q:ℝ) ^ (s / 2)) ^ 2 / (i:ℝ) ^ s := by
    intro s
    unfold OMA.S_mo_433512.e
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  simp_rw [heq]
  have hlim := tendsto_finsetSum i.primeFactors (fun q hq => q_lim i q
    (Nat.prime_of_mem_primeFactors hq).one_lt.le (Nat.le_of_mem_primeFactors hq) hi)
  rw [Finset.sum_ite_eq'] at hlim
  have hmem : i ∈ i.primeFactors ↔ i.Prime := by
    rw [Nat.mem_primeFactors]
    constructor
    · exact fun h => h.1
    · exact fun h => ⟨h, dvd_refl i, by omega⟩
  by_cases hp : i.Prime
  · rw [if_pos (hmem.2 hp)] at hlim
    rw [if_pos hp]
    exact hlim
  · rw [if_neg (fun h => hp (hmem.1 h))] at hlim
    rw [if_neg hp]
    exact hlim

theorem term (n i : ℕ) (hi : 2 ≤ i) :
    Tendsto (fun s : ℝ => 1 / (i:ℝ) ^ s *
      ((Nat.primeCounting (n / i) : ℝ) + OMA.S_mo_433512.e s i)) atTop
      (𝓝 (if i.Prime then 1 else 0)) := by
  have hi1 : (1:ℝ) < i := by exact_mod_cast hi
  simp_rw [mul_add]
  have h1 := (inv_pow_lim _ hi1).mul_const (Nat.primeCounting (n / i) : ℝ)
  rw [zero_mul] at h1
  have := h1.add (e_lim i hi)
  rw [zero_add] at this
  exact this

theorem sum_primes (n : ℕ) :
    ∑ i ∈ Finset.Icc 2 n, (if i.Prime then (1:ℝ) else 0) = (Nat.primeCounting n : ℝ) := by
  rw [Finset.sum_boole, ← Nat.primesLE_card_eq_primeCounting, Nat.primesLE_eq_filter_Icc_two]
  try simp

end MO433512Aux

theorem OMA.solution : type_of% @OMA.S_mo_433512.main := by
  intro n _
  have hS := tendsto_finsetSum (Finset.Icc 2 n)
    (fun i hi => MO433512Aux.term n i (Finset.mem_Icc.1 hi).1)
  rw [MO433512Aux.sum_primes] at hS
  have hD : Tendsto (fun s : ℝ => 1 / (2 * (riemannZeta (s:ℂ)).re - 1)) atTop (𝓝 1) := by
    have h1 := (MO433512Aux.zeta_lim.const_mul 2).sub_const 1
    have h2 := tendsto_const_nhds (x := (1:ℝ)) |>.div h1 (by norm_num)
    norm_num at h2
    exact h2
  have := hD.mul hS
  rw [one_mul] at this
  exact this
