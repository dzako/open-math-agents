import OMAStatements.S_arxiv_2311_13071
import Mathlib

namespace OMA.P_arxiv_2311_13071

open OMA.S_arxiv_2311_13071

lemma term_eq (α x c : ℝ) (m k : ℕ) :
    (α * x) ^ m / (m.factorial : ℝ) * ((α ^ 2 * c) ^ k / (k.factorial : ℝ))
      = α ^ (2 * k + m) / ((2 * k + m).factorial : ℝ)
        * (((2 * k + m).descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * c ^ k * x ^ m) := by
  have hle : 2 * k ≤ 2 * k + m := by omega
  have hd0 : (m.factorial : ℝ) * ((2 * k + m).descFactorial (2 * k) : ℝ)
      = ((2 * k + m).factorial : ℝ) := by
    have := Nat.factorial_mul_descFactorial hle
    rw [show 2 * k + m - 2 * k = m by omega] at this
    exact_mod_cast this
  have hmf : (m.factorial : ℝ) ≠ 0 := by positivity
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hdf : ((2 * k + m).descFactorial (2 * k) : ℝ) ≠ 0 := by
    have : (2 * k + m).descFactorial (2 * k) ≠ 0 := by
      rw [Ne, Nat.descFactorial_eq_zero_iff_lt]; omega
    exact_mod_cast this
  rw [← hd0]
  field_simp
  ring

noncomputable def GG (u v : ℝ) (q : ℕ × ℕ) : ℝ := if 2 * q.2 ≤ q.1 then
    u ^ (q.1 - 2 * q.2) / ((q.1 - 2 * q.2).factorial : ℝ) * (v ^ q.2 / (q.2.factorial : ℝ)) else 0

def gmap (p : ℕ × ℕ) : ℕ × ℕ := (p.1 + 2 * p.2, p.2)

lemma gmap_inj : Function.Injective gmap := by
  intro p q hpq
  simp only [gmap, Prod.mk.injEq] at hpq
  ext <;> omega

lemma GG_comp (u v : ℝ) : GG u v ∘ gmap
    = fun p : ℕ × ℕ => u ^ p.1 / (p.1.factorial : ℝ) * (v ^ p.2 / (p.2.factorial : ℝ)) := by
  funext p
  have h1 : 2 * p.2 ≤ p.1 + 2 * p.2 := by omega
  have h2 : p.1 + 2 * p.2 - 2 * p.2 = p.1 := by omega
  simp only [Function.comp, GG, gmap, h1, if_true, h2]

lemma GG_zero (u v : ℝ) : ∀ q ∉ Set.range gmap, GG u v q = 0 := by
  intro q hq
  have : ¬ 2 * q.2 ≤ q.1 := by
    intro hle
    apply hq
    refine ⟨(q.1 - 2 * q.2, q.2), ?_⟩
    simp only [gmap]
    ext
    · show q.1 - 2 * q.2 + 2 * q.2 = q.1
      omega
    · rfl
  simp only [GG, this, if_false]

lemma GG_fib (u v : ℝ) (n : ℕ) :
    HasSum (fun k => GG u v (n, k)) (∑ k ∈ Finset.range (n + 1), GG u v (n, k)) := by
  apply hasSum_sum_of_ne_finset_zero
  intro k hk
  simp only [Finset.mem_range] at hk
  have : ¬ 2 * k ≤ n := by omega
  simp only [GG, this, if_false]

lemma GG_sum (α t x : ℝ) (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), GG (α * x) (α ^ 2 * (-t / 2)) (n, k)
      = α ^ n / (n.factorial : ℝ) * h n t x := by
  unfold h
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : 2 * k ≤ n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    have hm : 2 * k + m - 2 * k = m := by omega
    simp only [GG, hk, if_true, hm]
    exact term_eq α x (-t / 2) m k
  · have hd : n.descFactorial (2 * k) = 0 := Nat.descFactorial_eq_zero_iff_lt.mpr (by omega)
    simp only [GG, hk, if_false, hd, Nat.cast_zero, zero_div, zero_mul, mul_zero]

lemma prodSum (u v : ℝ) : HasSum (fun p : ℕ × ℕ => u ^ p.1 / (p.1.factorial : ℝ) * (v ^ p.2 / (p.2.factorial : ℝ)))
    (Real.exp u * Real.exp v) := by
  have hu : HasSum (fun i : ℕ => u ^ i / (i.factorial : ℝ)) (Real.exp u) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp u
  have hv : HasSum (fun i : ℕ => v ^ i / (i.factorial : ℝ)) (Real.exp v) := by
    rw [Real.exp_eq_exp_ℝ]; exact NormedSpace.expSeries_div_hasSum_exp v
  have hs : Summable (fun p : ℕ × ℕ => u ^ p.1 / (p.1.factorial : ℝ) * (v ^ p.2 / (p.2.factorial : ℝ))) :=
    summable_mul_of_summable_norm (f := fun i : ℕ => u ^ i / (i.factorial : ℝ))
      (g := fun i : ℕ => v ^ i / (i.factorial : ℝ))
      (NormedSpace.norm_expSeries_div_summable u) (NormedSpace.norm_expSeries_div_summable v)
  exact hu.mul hv hs

lemma GG_hasSum (u v : ℝ) : HasSum (GG u v) (Real.exp u * Real.exp v) := by
  have h1 : HasSum (GG u v ∘ gmap) (Real.exp u * Real.exp v) := by
    rw [GG_comp]; exact prodSum u v
  exact (gmap_inj.hasSum_iff (GG_zero u v)).mp h1

lemma gen (α t x : ℝ) : HasSum (fun n : ℕ => α ^ n / (n.factorial : ℝ) * h n t x)
    (Real.exp (α * x - α ^ 2 * t / 2)) := by
  have hS : HasSum (fun n => ∑ k ∈ Finset.range (n + 1), GG (α * x) (α ^ 2 * (-t / 2)) (n, k))
      (Real.exp (α * x) * Real.exp (α ^ 2 * (-t / 2))) :=
    (GG_hasSum (α * x) (α ^ 2 * (-t / 2))).prod_fiberwise (GG_fib _ _)
  have he : Real.exp (α * x) * Real.exp (α ^ 2 * (-t / 2)) = Real.exp (α * x - α ^ 2 * t / 2) := by
    rw [← Real.exp_add]; congr 1; ring
  have hfun : (fun n => ∑ k ∈ Finset.range (n + 1), GG (α * x) (α ^ 2 * (-t / 2)) (n, k))
      = fun n : ℕ => α ^ n / (n.factorial : ℝ) * h n t x := by
    funext n; exact GG_sum α t x n
  rw [he, hfun] at hS
  exact hS

lemma hasDerivX (n : ℕ) (t x : ℝ) : HasDerivAt (fun y => h n t y)
    (∑ k ∈ Finset.range (n + 1), (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k
      * (((n - 2 * k : ℕ) : ℝ) * x ^ (n - 2 * k - 1))) x := by
  unfold h
  apply HasDerivAt.fun_sum
  intro k _
  exact (hasDerivAt_pow (n - 2 * k) x).const_mul _

lemma hasDerivX2 (n : ℕ) (t x : ℝ) : HasDerivAt (fun y => deriv (fun z => h n t z) y)
    (∑ k ∈ Finset.range (n + 1), (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k
      * (((n - 2 * k : ℕ) : ℝ) * (((n - 2 * k - 1 : ℕ) : ℝ) * x ^ (n - 2 * k - 1 - 1)))) x := by
  have hfun : (fun y => deriv (fun z => h n t z) y) = fun y =>
      ∑ k ∈ Finset.range (n + 1), (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ) * (-t / 2) ^ k
      * (((n - 2 * k : ℕ) : ℝ) * y ^ (n - 2 * k - 1)) := by
    funext y; exact (hasDerivX n t y).deriv
  rw [hfun]
  apply HasDerivAt.fun_sum
  intro k _
  exact ((hasDerivAt_pow (n - 2 * k - 1) x).const_mul _).const_mul _

lemma hasDerivT (n : ℕ) (t x : ℝ) : HasDerivAt (fun s => h n s x)
    (∑ k ∈ Finset.range (n + 1), (n.descFactorial (2 * k) : ℝ) / (k.factorial : ℝ)
      * ((k : ℝ) * (-t / 2) ^ (k - 1) * (-1 / 2)) * x ^ (n - 2 * k)) t := by
  unfold h
  apply HasDerivAt.fun_sum
  intro k _
  have h1 : HasDerivAt (fun s : ℝ => -s / 2) (-1 / 2) t := by
    simpa using ((hasDerivAt_id t).neg.div_const 2)
  exact ((h1.pow k).const_mul _).mul_const _

lemma partD (n : ℕ) (t x : ℝ) (hn : 1 ≤ n) :
    deriv (fun y => h n t y) x = n * h (n - 1) t x := by
  rw [(hasDerivX n t x).deriv]
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ]
  have hlast : (m + 1 - 2 * (m + 1) : ℕ) = 0 := by omega
  rw [hlast]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  have hm1 : m + 1 - 1 = m := by omega
  rw [hm1]
  unfold h
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro k _
  have hnat : (m + 1).descFactorial (2 * k) * (m + 1 - 2 * k) = (m + 1) * m.descFactorial (2 * k) := by
    have a := Nat.descFactorial_succ (m + 1) (2 * k)
    have b := Nat.succ_descFactorial_succ m (2 * k)
    rw [a] at b
    linarith
  have key : ((m + 1).descFactorial (2 * k) : ℝ) * ((m + 1 - 2 * k : ℕ) : ℝ)
      = ((m + 1 : ℕ) : ℝ) * (m.descFactorial (2 * k) : ℝ) := by exact_mod_cast hnat
  have he : m + 1 - 2 * k - 1 = m - 2 * k := by omega
  rw [he]
  linear_combination ((-t / 2) ^ k * x ^ (m - 2 * k) / (k.factorial : ℝ)) * key

lemma partC (n : ℕ) (t x : ℝ) :
    deriv (fun s => h n s x) t + 1 / 2 * deriv (fun y => deriv (fun z => h n t z) y) x = 0 := by
  rw [(hasDerivT n t x).deriv, (hasDerivX2 n t x).deriv]
  rw [Finset.sum_range_succ', Finset.sum_range_succ]
  have hlast : (n - 2 * n : ℕ) = 0 := by omega
  rw [hlast]
  simp only [Nat.cast_zero, zero_mul, mul_zero, add_zero]
  rw [Finset.mul_sum, ← Finset.sum_add_distrib]
  apply Finset.sum_eq_zero
  intro k _
  have hnat : n.descFactorial (2 * (k + 1)) = (n - (2 * k + 1)) * ((n - 2 * k) * n.descFactorial (2 * k)) := by
    rw [show 2 * (k + 1) = 2 * k + 1 + 1 by ring, Nat.descFactorial_succ, Nat.descFactorial_succ]
  have key : (n.descFactorial (2 * (k + 1)) : ℝ)
      = (n.descFactorial (2 * k) : ℝ) * ((n - 2 * k : ℕ) : ℝ) * ((n - 2 * k - 1 : ℕ) : ℝ) := by
    rw [hnat, show n - (2 * k + 1) = n - 2 * k - 1 by omega]
    push_cast
    ring
  have hf : ((k + 1).factorial : ℝ) = ((k : ℝ) + 1) * (k.factorial : ℝ) := by
    rw [Nat.factorial_succ]; push_cast; ring
  have he : n - 2 * (k + 1) = n - 2 * k - 1 - 1 := by omega
  have hk1 : k + 1 - 1 = k := by omega
  rw [key, hf, he, hk1]
  have hkf : (k.factorial : ℝ) ≠ 0 := by positivity
  have hk : (k : ℝ) + 1 ≠ 0 := by positivity
  push_cast
  field_simp
  ring

theorem solution_main : type_of% @OMA.S_arxiv_2311_13071.main := by
  refine ⟨gen, ?_, partC, partD, ?_⟩
  · intro t x
    constructor
    · simp [h]
    · simp [h, Finset.sum_range_succ]
  · intro n hn
    unfold h
    apply Finset.sum_eq_zero
    intro k _
    rcases Nat.eq_zero_or_pos k with hk | hk
    · subst hk
      simp
      omega
    · simp [zero_pow (Nat.pos_iff_ne_zero.mp hk)]

end OMA.P_arxiv_2311_13071

theorem OMA.solution : type_of% @OMA.S_arxiv_2311_13071.main :=
  OMA.P_arxiv_2311_13071.solution_main
