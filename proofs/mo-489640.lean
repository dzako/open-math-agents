import OMAStatements.S_mo_489640
import Mathlib

/-!
Let `c n = (-1)^n / (n+1)` and `f n p = ((c n - 1) * p.1, 1 - exp (-(n * p.1^2)))`. Each `f n` is
smooth, and `f n p → (-p.1, if p.1 = 0 then 0 else 1)` because `c n → 0`. The first coordinate
of the iterates is `(c n - 1)^k * p.1`. For even `n` we have `|c n - 1| < 1`, so the iterates
tend to `0`. For odd `n` we have `|c n - 1| > 1`, so the iterates stay away from `0` unless
`p.1 = 0`. The only fixed point is `0` because `c n - 1 ≠ 1`. The limit map jumps along
`(1/(k+1), 0)`.
-/

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_489640.main := by
  have habs : ∀ n : ℕ, ‖(-1 : ℝ) ^ n / ((n : ℝ) + 1)‖ = 1 / ((n : ℝ) + 1) := by
    intro n
    rw [norm_div, norm_pow, norm_neg, norm_one, one_pow,
      Real.norm_of_nonneg (by positivity : (0 : ℝ) ≤ (n : ℝ) + 1)]
  obtain ⟨c, hc0, hcb, hceven, hcodd⟩ : ∃ c : ℕ → ℝ, Tendsto c atTop (𝓝 0) ∧
      (∀ n, |c n| ≤ 1) ∧ (∀ n, 0 < c (2 * n)) ∧ (∀ n, c (2 * n + 1) < 0) := by
    refine ⟨fun n => (-1 : ℝ) ^ n / ((n : ℝ) + 1),
      squeeze_zero_norm (fun n => (habs n).le) tendsto_one_div_add_atTop_nhds_zero_nat,
      fun n => ?_, fun n => ?_, fun n => ?_⟩
    · show |(-1 : ℝ) ^ n / ((n : ℝ) + 1)| ≤ 1
      rw [← Real.norm_eq_abs, habs n, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ) + 1),
        one_mul]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    · show 0 < (-1 : ℝ) ^ (2 * n) / (((2 * n : ℕ) : ℝ) + 1)
      rw [pow_mul, neg_one_sq, one_pow]
      positivity
    · show (-1 : ℝ) ^ (2 * n + 1) / (((2 * n + 1 : ℕ) : ℝ) + 1) < 0
      rw [pow_succ, pow_mul, neg_one_sq, one_pow, one_mul]
      exact div_neg_of_neg_of_pos (by norm_num) (by positivity)
  obtain ⟨F, hF⟩ : ∃ F : ℕ → ℝ × ℝ → ℝ × ℝ, ∀ n p,
      F n p = ((c n - 1) * p.1, 1 - Real.exp (-((n : ℝ) * p.1 ^ 2))) :=
    ⟨fun n p => ((c n - 1) * p.1, 1 - Real.exp (-((n : ℝ) * p.1 ^ 2))), fun _ _ => rfl⟩
  have hit1 : ∀ n k p, ((F n)^[k] p).1 = (c n - 1) ^ k * p.1 := by
    intro n k
    induction k with
    | zero => intro p; simp
    | succ k ih =>
      intro p
      rw [Function.iterate_succ_apply', hF]
      dsimp only
      rw [ih]
      ring
  have hit2 : ∀ n k p, ((F n)^[k + 1] p).2 =
      1 - Real.exp (-((n : ℝ) * ((c n - 1) ^ k * p.1) ^ 2)) := by
    intro n k p
    rw [Function.iterate_succ_apply', hF]
    dsimp only
    rw [hit1]
  refine ⟨F, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n
    rw [show F n = fun p => ((c n - 1) * p.1, 1 - Real.exp (-((n : ℝ) * p.1 ^ 2))) from
      funext (hF n)]
    exact (contDiff_const.mul contDiff_fst).prodMk
      (contDiff_const.sub (Real.contDiff_exp.comp (contDiff_const.mul (contDiff_fst.pow 2)).neg))
  · intro p
    refine Tendsto.congr (fun n => (hF n p).symm) ?_
    show Tendsto _ atTop (𝓝 (-p.1, if p.1 = 0 then (0 : ℝ) else 1))
    refine Tendsto.prodMk_nhds ?_ ?_
    · have := (hc0.sub_const 1).mul_const p.1
      rwa [zero_sub, neg_one_mul] at this
    · by_cases h : p.1 = 0
      · rw [if_pos h]
        refine tendsto_const_nhds.congr (fun n => ?_)
        rw [h]
        simp
      · rw [if_neg h]
        have hpos : 0 < p.1 ^ 2 := lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
        have hmul : Tendsto (fun n : ℕ => (n : ℝ) * p.1 ^ 2) atTop atTop :=
          tendsto_natCast_atTop_atTop.atTop_mul_const hpos
        have he : Tendsto (fun n : ℕ => Real.exp (-((n : ℝ) * p.1 ^ 2))) atTop (𝓝 0) :=
          Real.tendsto_exp_neg_atTop_nhds_zero.comp hmul
        have := (tendsto_const_nhds : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1)).sub he
        rwa [sub_zero] at this
  · intro hcont
    have hu : Tendsto (fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ))) atTop (𝓝 0) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.prodMk_nhds tendsto_const_nhds
    have hT := (continuous_snd.tendsto _).comp (hcont.tendsto.comp hu)
    have hfun : (Prod.snd ∘ OMA.S_mo_489640.limitMap ∘
        fun k : ℕ => ((1 : ℝ) / ((k : ℝ) + 1), (0 : ℝ))) = fun _ => (1 : ℝ) := by
      funext k
      show (if (1 : ℝ) / ((k : ℝ) + 1) = 0 then (0 : ℝ) else 1) = 1
      exact if_neg (by positivity : (1 : ℝ) / ((k : ℝ) + 1) ≠ 0)
    have h0 : (OMA.S_mo_489640.limitMap 0).2 = 0 := by
      show (if (0 : ℝ × ℝ).1 = 0 then (0 : ℝ) else 1) = 0
      exact if_pos rfl
    rw [hfun, h0] at hT
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hT)
  · intro p
    constructor
    · intro h
      have h1 : -p.1 = p.1 := congrArg Prod.fst h
      have hp1 : p.1 = 0 := by linarith
      have h2 : (if p.1 = 0 then (0 : ℝ) else 1) = p.2 := congrArg Prod.snd h
      rw [if_pos hp1] at h2
      exact Prod.ext hp1 h2.symm
    · rintro rfl
      refine Prod.ext ?_ ?_
      · show -(0 : ℝ) = 0
        exact neg_zero
      · show (if (0 : ℝ × ℝ).1 = 0 then (0 : ℝ) else 1) = (0 : ℝ × ℝ).2
        exact if_pos rfl
  · intro n p
    rw [hF]
    constructor
    · intro h
      have h1 : (c n - 1) * p.1 = p.1 := congrArg Prod.fst h
      have h2 : 1 - Real.exp (-((n : ℝ) * p.1 ^ 2)) = p.2 := congrArg Prod.snd h
      have h3 : (c n - 2) * p.1 = 0 := by linear_combination h1
      have hp1 : p.1 = 0 :=
        (mul_eq_zero.1 h3).resolve_left (by linarith [(abs_le.1 (hcb n)).2] : c n - 2 < 0).ne
      have hp2 : p.2 = 0 := by
        rw [← h2, hp1]
        simp
      exact Prod.ext hp1 hp2
    · rintro rfl
      refine Prod.ext ?_ ?_ <;> simp
  · intro n
    refine Set.eq_univ_of_forall fun p => ?_
    show Tendsto (fun k : ℕ => (F (2 * n))^[k] p) atTop (𝓝 0)
    refine (Filter.tendsto_add_atTop_iff_nat 1).1 ?_
    have hμ : |c (2 * n) - 1| < 1 := by
      rw [abs_lt]
      constructor <;> linarith [hceven n, (abs_le.1 (hcb (2 * n))).2]
    have h1 : Tendsto (fun k : ℕ => (c (2 * n) - 1) ^ k * p.1) atTop (𝓝 0) := by
      have := (tendsto_pow_atTop_nhds_zero_of_abs_lt_one hμ).mul_const p.1
      rwa [zero_mul] at this
    have h1' : Tendsto (fun k : ℕ => (c (2 * n) - 1) ^ (k + 1) * p.1) atTop (𝓝 0) :=
      (Filter.tendsto_add_atTop_iff_nat 1).2 h1
    have hc : Continuous (fun x : ℝ => 1 - Real.exp (-(((2 * n : ℕ) : ℝ) * x ^ 2))) := by
      fun_prop
    have h2 : Tendsto (fun k : ℕ =>
        1 - Real.exp (-(((2 * n : ℕ) : ℝ) * ((c (2 * n) - 1) ^ k * p.1) ^ 2))) atTop (𝓝 0) :=
      (hc.tendsto' 0 0 (by simp)).comp h1
    exact (h1'.prodMk_nhds h2).congr
      (fun k => (Prod.ext (hit1 (2 * n) (k + 1) p) (hit2 (2 * n) k p)).symm)
  · intro n
    ext p
    constructor
    · intro hp
      have hp' : Tendsto (fun k : ℕ => (F (2 * n + 1))^[k] p) atTop (𝓝 0) := hp
      show p.1 = 0
      by_contra h
      have h1 : Tendsto (fun k : ℕ => ((F (2 * n + 1))^[k] p).1) atTop (𝓝 0) :=
        (continuous_fst.tendsto _).comp hp'
      obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 h1 |p.1| (abs_pos.2 h)
      have hN' := hN N le_rfl
      rw [Real.dist_eq, sub_zero, hit1, abs_mul, abs_pow] at hN'
      have hμ : 1 ≤ |c (2 * n + 1) - 1| := by
        rw [abs_of_neg (by linarith [hcodd n])]
        linarith [hcodd n]
      have hpow : 1 ≤ |c (2 * n + 1) - 1| ^ N := one_le_pow₀ hμ
      nlinarith [abs_nonneg p.1, abs_pos.2 h]
    · intro hp
      have hp' : p.1 = 0 := hp
      show Tendsto (fun k : ℕ => (F (2 * n + 1))^[k] p) atTop (𝓝 0)
      refine (Filter.tendsto_add_atTop_iff_nat 1).1 ?_
      refine tendsto_const_nhds.congr (fun k => ?_)
      refine Prod.ext ?_ ?_
      · rw [Prod.fst_zero, hit1, hp', mul_zero]
      · rw [Prod.snd_zero, hit2, hp']
        simp
