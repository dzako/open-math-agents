import OMAReductions.R_oeis_a058914_R1_H2_R1
import Mathlib

/-!
# `oeis-a058914.R1.H2.R1.H1` — localisation of the lower-half fixed point

Obligation: `OMA.R_oeis_a058914_R1_H2_R1.H1`.  For every continuous
`f : ℝ → ℝ` on `[0,1]` satisfying Minkowski's two functional equations
`f (x/(x+1)) = f x / 2` and `f (1-x) = 1 - f x`, every fixed point
`x ∈ (0, 1/2)` lies in `[5/12, 3/7]`.

This is a step of the merged reduction `reductions/oeis-a058914.R1.H2.R1.lean`;
it is strictly weaker than the source conjecture (which asks for exactly five
fixed points of the question-mark function and is open).

## PROOF MAP (declaration names, in order of appearance)

Stage 1 — value chains (`namespace OMA.A058914H1Cert`, sections below):
  `stepL`, `stepS` (one-step Stern–Brocot recursions for the two equations),
  `cert_values` (the exact rational values f(8/21)=21/64, f(11/27)=97/256,
  f(5/12)=13/32, f(3/13)=7/64, f(1/4)=1/8 consumed by the two covers).
Stage 2 — interval/obstruction lemmas (`namespace OMA.A058914H1Excl`):
  `not_fixed_of_le_third` (tail `(0,1/3]`, via the family `f (1/n) = 1/2^(n-1)`),
  `not_fixed_mid` (three closed intervals covering `[1/3,5/12]`, each with `f b < a`),
  `mult_tail` (upper tail `(0,1/4]`: `f s < s/(2-s)` from the multiplicative family),
  `upper_region` (the scaling identity turns a fixed point `x = 1/2 - t > 3/7` into
  `f s = s/(2-s)` for `s = 4t/(1+2t) ∈ (0,1/4]`, contradicting `mult_tail`).
Stage 3 — closure: `no_fixed_outside_min` (hypotheses: monotonicity, the two
equations, the scaling identity `hI`, the family `hfam`).
Stage 4 — base identities (`namespace OMA.A058914H1Ids`): `f_zero`, `f_one`,
`f_inv_nat` (the `hfam` family), `half_scaling` (the `hI` scaling identity).
Stage 5 — monotonicity (`namespace OMA.H1Mono`): `grid` gives `X n 0 = 0`,
  `X n (2^(n+1)) = 1`, strict monotonicity in k, reflection, the VALUE formula
  `f (X n k) = k/2^(n+1)` and the nesting `X n k = X (n+m) (2^m k)`;
  `cover_rat` (induction on a+b) shows every rational in (0,1) is a grid point,
  `S_strict` that f is strictly increasing on the grid union, `closure_rat_Ioo_right`
  / `closure_rat_Ioo_left` + `le_of_le_grid` / `grid_le_of_le` that continuity on
  `Icc 0 1` extends the grid inequalities to all of `Icc 0 1`; `mono_solution` is
  the resulting `MonotoneOn f (Icc 0 1)`. This is the only analytic input.
Stage 6 — `theorem OMA.solution` at ROOT: assembles stages 1-5 into `H1`.

Attribution: the `dyadic_value` recursion is that of the merged
`reductions/oeis-a058914.R1.H2.R1.lean` (see the path citations in the sections
below); everything else was proved in this workstream.
-/

-- Credit: @MBimrose

/-!
# A058914 / `H1` — exclusion assembly: no fixed point outside `[5/12, 3/7]`

Obligation `oeis-a058914.R1.H2.R1.H1` (Minkowski's question-mark function `?`): every fixed
point `x` of a monotone solution of Minkowski's two functional equations, `0 < x < 1/2`,
lies in `[5/12, 3/7]`.

Inputs (all kernel-checked elsewhere, cited):

* monotonicity `M` — `MonotoneOn f (Icc 0 1)` (worker `sw-4px.11.2.2`);
* the ten exact rational values `V` of `.oma/scratch/oeis-a058914.h1cert.lean`
  (`theorem OMA.A058914H1Cert.certificate_values`); its Stern–Brocot rewriting chains
  are copied verbatim below (the `dyadic_value` recursion of `reductions/oeis-a058914.R1.H2.R1.lean`);
* the certificate spec `artifacts/sw-4px.11/oeis-a058914/h1-certificate.md` §2, §3, §4
  (workstream `sw-4px.11.2.3`).

Structure of the proof.

*Lower half* `x < 5/12`:
  * tail `x ∈ (0,1/3]` — `n = ⌊1/x⌋ ≥ 3` gives `1/(n+1) < x ≤ 1/n` and hence
    `x = f x ≤ f(1/n) = 1/2^(n-1) ≤ 1/(n+1) < x`, using `2^(n-1) ≥ n+1`;
  * middle `1/3 < x < 5/12` — the 3 closed intervals
    `[1/3,8/21]`, `[8/21,11/27]`, `[11/27,5/12]` with
    `f(8/21)=21/64 < 1/3`, `f(11/27)=97/256 < 8/21`, `f(5/12)=13/32 < 11/27`.

*Upper half* `x > 3/7`: with `t = 1/2 - x ∈ (0,1/14)` and `s = 4t/(1+2t) ∈ (0,1/4]`, the
  scaling identity `hI` at a fixed point reads `f s = 2t = s/(2-s)`; this contradicts the
  *multiplicative tail* `f s < s/(2-s)` on `(0,1/4]`, which is proved from
  * `s ≤ 1/5`: `m = ⌊1/s⌋ ≥ 5`, `1/(m+1) < s ≤ 1/m`, so `f s ≤ 1/2^(m-1) ≤ 1/(2m+1) < s/(2-s)`
    (using `2^(m-1) ≥ 2m+1`), and
  * `1/5 ≤ s ≤ 3/13`, resp. `3/13 ≤ s ≤ 1/4`:
    `f s ≤ f(3/13) = 7/64 < s/(2-s)`, resp. `f s ≤ f(1/4) = 1/8 < s/(2-s)`.

Kernel-checked: the axiom audit printed at the end of the file lists only
`propext`, `Classical.choice`, `Quot.sound`.
-/

namespace OMA.A058914H1Excl

open Set

variable {f : ℝ → ℝ}

/-! ## The two Stern–Brocot rewrite steps (copied from `h1cert.lean`) -/

private theorem stepL (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f (x / (1 + x)) = f x / 2 := by
  rw [add_comm]
  exact left x hx

private theorem stepS (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = 1 - f x)
    {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : f (1 / (1 + x)) = 1 - f x / 2 := by
  have hpos : (0 : ℝ) < 1 + x := by linarith [hx.1]
  have hp : x / (1 + x) ∈ Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hx.1 hpos.le
    · rw [div_le_one hpos]
      linarith [hx.2]
  have h1 : f (x / (1 + x)) = f x / 2 := stepL left hx
  have hey : 1 / (1 + x) = 1 - x / (1 + x) := by
    field_simp
    ring
  rw [hey, refl _ hp, h1]

/-! ## The five endpoint values consumed below

Copied from `OMA.A058914H1Cert.certificate_values` in `.oma/scratch/oeis-a058914.h1cert.lean`
(only the Stern–Brocot nodes on the paths to `8/21`, `11/27`, `5/12`, `3/13`, `1/4`). -/

private theorem cert_values
    (left : ∀ x ∈ Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2)
    (refl : ∀ x ∈ Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) :
    f ((8:ℝ)/21) = 21/64 ∧ f ((11:ℝ)/27) = 97/256 ∧ f ((5:ℝ)/12) = 13/32 ∧
      f ((3:ℝ)/13) = 7/64 ∧ f ((1:ℝ)/4) = 1/8 := by
  have h0 : f (1/2 : ℝ) = (1/2 : ℝ) := by
    have h := refl (1/2 : ℝ) (by norm_num)
    norm_num at h
    linarith
  have h1 : f (1/3 : ℝ) = (1/4 : ℝ) := by
    have h := stepL left (x := (1/2 : ℝ)) (show (1/2 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : ((1/2 : ℝ) / (1 + (1/2 : ℝ))) = (1/3 : ℝ) := by norm_num
    rw [e, h0] at h
    norm_num at h
    exact h
  have h2 : f (1/4 : ℝ) = (1/8 : ℝ) := by
    have h := stepL left (x := (1/3 : ℝ)) (show (1/3 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : ((1/3 : ℝ) / (1 + (1/3 : ℝ))) = (1/4 : ℝ) := by norm_num
    rw [e, h1] at h
    norm_num at h
    exact h
  have h3 : f (1/5 : ℝ) = (1/16 : ℝ) := by
    have h := stepL left (x := (1/4 : ℝ)) (show (1/4 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : ((1/4 : ℝ) / (1 + (1/4 : ℝ))) = (1/5 : ℝ) := by norm_num
    rw [e, h2] at h
    norm_num at h
    exact h
  have h4 : f (5/6 : ℝ) = (31/32 : ℝ) := by
    have h := stepS left refl (x := (1/5 : ℝ)) (show (1/5 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : (1 / (1 + (1/5 : ℝ))) = (5/6 : ℝ) := by norm_num
    rw [e, h3] at h
    norm_num at h
    exact h
  have h5 : f (5/11 : ℝ) = (31/64 : ℝ) := by
    have h := stepL left (x := (5/6 : ℝ)) (show (5/6 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : ((5/6 : ℝ) / (1 + (5/6 : ℝ))) = (5/11 : ℝ) := by norm_num
    rw [e, h4] at h
    norm_num at h
    exact h
  have h6 : f (11/16 : ℝ) = (97/128 : ℝ) := by
    have h := stepS left refl (x := (5/11 : ℝ)) (show (5/11 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : (1 / (1 + (5/11 : ℝ))) = (11/16 : ℝ) := by norm_num
    rw [e, h5] at h
    norm_num at h
    exact h
  have h7 : f (11/27 : ℝ) = (97/256 : ℝ) := by
    have h := stepL left (x := (11/16 : ℝ)) (show (11/16 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : ((11/16 : ℝ) / (1 + (11/16 : ℝ))) = (11/27 : ℝ) := by norm_num
    rw [e, h6] at h
    norm_num at h
    exact h
  have h8 : f (2/3 : ℝ) = (3/4 : ℝ) := by
    have h := stepS left refl (x := (1/2 : ℝ)) (show (1/2 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : (1 / (1 + (1/2 : ℝ))) = (2/3 : ℝ) := by norm_num
    rw [e, h0] at h
    norm_num at h
    exact h
  have h9 : f (2/5 : ℝ) = (3/8 : ℝ) := by
    have h := stepL left (x := (2/3 : ℝ)) (show (2/3 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : ((2/3 : ℝ) / (1 + (2/3 : ℝ))) = (2/5 : ℝ) := by norm_num
    rw [e, h8] at h
    norm_num at h
    exact h
  have h10 : f (5/7 : ℝ) = (13/16 : ℝ) := by
    have h := stepS left refl (x := (2/5 : ℝ)) (show (2/5 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : (1 / (1 + (2/5 : ℝ))) = (5/7 : ℝ) := by norm_num
    rw [e, h9] at h
    norm_num at h
    exact h
  have h11 : f (5/12 : ℝ) = (13/32 : ℝ) := by
    have h := stepL left (x := (5/7 : ℝ)) (show (5/7 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : ((5/7 : ℝ) / (1 + (5/7 : ℝ))) = (5/12 : ℝ) := by norm_num
    rw [e, h10] at h
    norm_num at h
    exact h
  have h12 : f (3/5 : ℝ) = (5/8 : ℝ) := by
    have h := stepS left refl (x := (2/3 : ℝ)) (show (2/3 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : (1 / (1 + (2/3 : ℝ))) = (3/5 : ℝ) := by norm_num
    rw [e, h8] at h
    norm_num at h
    exact h
  have h13 : f (5/8 : ℝ) = (11/16 : ℝ) := by
    have h := stepS left refl (x := (3/5 : ℝ)) (show (3/5 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : (1 / (1 + (3/5 : ℝ))) = (5/8 : ℝ) := by norm_num
    rw [e, h12] at h
    norm_num at h
    exact h
  have h14 : f (8/13 : ℝ) = (21/32 : ℝ) := by
    have h := stepS left refl (x := (5/8 : ℝ)) (show (5/8 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : (1 / (1 + (5/8 : ℝ))) = (8/13 : ℝ) := by norm_num
    rw [e, h13] at h
    norm_num at h
    exact h
  have h15 : f (8/21 : ℝ) = (21/64 : ℝ) := by
    have h := stepL left (x := (8/13 : ℝ)) (show (8/13 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : ((8/13 : ℝ) / (1 + (8/13 : ℝ))) = (8/21 : ℝ) := by norm_num
    rw [e, h14] at h
    norm_num at h
    exact h
  have h18 : f (3/4 : ℝ) = (7/8 : ℝ) := by
    have h := stepS left refl (x := (1/3 : ℝ)) (show (1/3 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : (1 / (1 + (1/3 : ℝ))) = (3/4 : ℝ) := by norm_num
    rw [e, h1] at h
    norm_num at h
    exact h
  have h19 : f (3/7 : ℝ) = (7/16 : ℝ) := by
    have h := stepL left (x := (3/4 : ℝ)) (show (3/4 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : ((3/4 : ℝ) / (1 + (3/4 : ℝ))) = (3/7 : ℝ) := by norm_num
    rw [e, h18] at h
    norm_num at h
    exact h
  have h22 : f (3/10 : ℝ) = (7/32 : ℝ) := by
    have h := stepL left (x := (3/7 : ℝ)) (show (3/7 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : ((3/7 : ℝ) / (1 + (3/7 : ℝ))) = (3/10 : ℝ) := by norm_num
    rw [e, h19] at h
    norm_num at h
    exact h
  have h23 : f (3/13 : ℝ) = (7/64 : ℝ) := by
    have h := stepL left (x := (3/10 : ℝ)) (show (3/10 : ℝ) ∈ Icc (0:ℝ) 1 by norm_num)
    have e : ((3/10 : ℝ) / (1 + (3/10 : ℝ))) = (3/13 : ℝ) := by norm_num
    rw [e, h22] at h
    norm_num at h
    exact h
  exact ⟨h15, h7, h11, h23, h2⟩

/-! ## Two elementary power bounds -/

private lemma pow_ge_add_two_nat : ∀ m : ℕ, 2 ≤ m → m + 2 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      calc k + 1 + 2 = k + 3 := by ring
        _ ≤ 2 * (k + 2) := by omega
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- `n + 1 ≤ 2^(n-1)` for `n ≥ 3`. -/
private lemma pow_ge_succ_nat (n : ℕ) (hn : 3 ≤ n) : n + 1 ≤ 2 ^ (n - 1) := by
  have h := pow_ge_add_two_nat (n - 1) (by omega)
  have e : n - 1 + 2 = n + 1 := by omega
  rwa [e] at h

/-- `2m + 3 ≤ 2^m` for `m ≥ 4`. -/
private lemma pow_ge_two_mul_add_three_nat : ∀ m : ℕ, 4 ≤ m → 2 * m + 3 ≤ 2 ^ m := by
  intro m hm
  induction m, hm using Nat.le_induction with
  | base => norm_num
  | succ k hk ih =>
      calc 2 * (k + 1) + 3 = 2 * k + 5 := by ring
        _ ≤ 2 * (2 * k + 3) := by omega
        _ ≤ 2 * 2 ^ k := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- `2n + 1 ≤ 2^(n-1)` for `n ≥ 5`. -/
private lemma pow_ge_two_mul_nat (n : ℕ) (hn : 5 ≤ n) : 2 * n + 1 ≤ 2 ^ (n - 1) := by
  have h := pow_ge_two_mul_add_three_nat (n - 1) (by omega)
  have e : 2 * (n - 1) + 3 = 2 * n + 1 := by omega
  rwa [e] at h

/-! ## The additive tail: nothing in `(0,1/3]` is fixed -/

private theorem not_fixed_of_le_third
    (mono : MonotoneOn f (Icc (0:ℝ) 1))
    (hfam : ∀ n : ℕ, 3 ≤ n → f (1/n) = 1/(2:ℝ)^(n-1))
    {x : ℝ} (hx0 : 0 < x) (hx3 : x ≤ 1/3) (hfix : f x = x) : False := by
  have hxmem : x ∈ Icc (0:ℝ) 1 := ⟨le_of_lt hx0, by linarith⟩
  have hx_inv : (3:ℝ) ≤ 1/x := by
    have h := one_div_le_one_div_of_le hx0 hx3
    have e : (1:ℝ)/(1/3) = 3 := by norm_num
    linarith
  set n : ℕ := Nat.floor (1/x) with hn
  have hn3 : 3 ≤ n := by rw [hn]; exact Nat.le_floor hx_inv
  have hnpos : (0:ℝ) < (n:ℝ) := by
    have : 0 < n := by omega
    exact_mod_cast this
  have hfl : (n:ℝ) ≤ 1/x := by rw [hn]; exact Nat.floor_le (by positivity)
  have hle : x ≤ 1/(n:ℝ) := by
    have h := one_div_le_one_div_of_le hnpos hfl
    have e : (1:ℝ)/(1/x) = x := by field_simp
    rwa [e] at h
  have hs_lt : 1/((n:ℝ)+1) < x := by
    have hlt : 1/x < (n:ℝ) + 1 := by rw [hn]; exact Nat.lt_floor_add_one (1/x)
    have h1 : 1 < ((n:ℝ)+1) * x := (div_lt_iff₀ hx0).mp hlt
    have hp : (0:ℝ) < (n:ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hp]
    linarith
  have hmem1n : (1/(n:ℝ)) ∈ Icc (0:ℝ) 1 := by
    constructor
    · positivity
    · rw [div_le_one hnpos]
      exact_mod_cast (by omega : (1:ℕ) ≤ n)
  have hfx : x ≤ f (1/(n:ℝ)) := by
    rw [← hfix]
    exact mono hxmem hmem1n hle
  have hfamn : f (1/(n:ℝ)) = 1/(2:ℝ)^(n-1) := hfam n hn3
  have hmid : x ≤ 1/(2:ℝ)^(n-1) := by
    rw [← hfamn]
    exact hfx
  have hpow : (1:ℝ)/(2:ℝ)^(n-1) ≤ 1/((n:ℝ)+1) := by
    apply one_div_le_one_div_of_le (by positivity)
    exact_mod_cast pow_ge_succ_nat n hn3
  linarith

/-! ## The multiplicative tail: `f s < s/(2-s)` on `(0,1/4]` -/

private theorem mul_tail
    (mono : MonotoneOn f (Icc (0:ℝ) 1))
    (hfam : ∀ n : ℕ, 3 ≤ n → f (1/n) = 1/(2:ℝ)^(n-1))
    (h313 : f ((3:ℝ)/13) = 7/64) (h14 : f ((1:ℝ)/4) = 1/8)
    {s : ℝ} (hs0 : 0 < s) (hs4 : s ≤ 1/4) : f s < s/(2-s) := by
  have hs1 : s < 1 := by linarith
  have hmem : s ∈ Icc (0:ℝ) 1 := ⟨le_of_lt hs0, le_of_lt hs1⟩
  have hden : (0:ℝ) < 2 - s := by linarith
  rcases le_or_gt s (1/5) with h5 | h5
  · -- family region: `s ≤ 1/5`
    have hs_inv : (5:ℝ) ≤ 1/s := by
      have h := one_div_le_one_div_of_le hs0 h5
      have e : (1:ℝ)/(1/5) = 5 := by norm_num
      linarith
    set m : ℕ := Nat.floor (1/s) with hm
    have hm5 : 5 ≤ m := by rw [hm]; exact Nat.le_floor hs_inv
    have hmpos : (0:ℝ) < (m:ℝ) := by
      have : 0 < m := by omega
      exact_mod_cast this
    have hfl : (m:ℝ) ≤ 1/s := by rw [hm]; exact Nat.floor_le (by positivity)
    have hle : s ≤ 1/(m:ℝ) := by
      have h := one_div_le_one_div_of_le hmpos hfl
      have e : (1:ℝ)/(1/s) = s := by field_simp
      rwa [e] at h
    have hs_lt : 1/((m:ℝ)+1) < s := by
      have hlt : 1/s < (m:ℝ) + 1 := by rw [hm]; exact Nat.lt_floor_add_one (1/s)
      have h1 : 1 < ((m:ℝ)+1) * s := (div_lt_iff₀ hs0).mp hlt
      have hp : (0:ℝ) < (m:ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hp]
      linarith
    have hmem1m : (1/(m:ℝ)) ∈ Icc (0:ℝ) 1 := by
      constructor
      · positivity
      · rw [div_le_one hmpos]
        exact_mod_cast (by omega : (1:ℕ) ≤ m)
    have hfs : f s ≤ f (1/(m:ℝ)) := mono hmem hmem1m hle
    have hfamm : f (1/(m:ℝ)) = 1/(2:ℝ)^(m-1) := hfam m (by omega)
    have hpow : (1:ℝ)/(2:ℝ)^(m-1) ≤ 1/(2*(m:ℝ)+1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast pow_ge_two_mul_nat m hm5
    have hkey : (1:ℝ)/(2*(m:ℝ)+1) < s/(2-s) := by
      have h1 : (1:ℝ) < s * ((m:ℝ)+1) :=
        (div_lt_iff₀ (by positivity : (0:ℝ) < (m:ℝ)+1)).mp hs_lt
      rw [div_lt_div_iff₀ (by positivity : (0:ℝ) < 2*(m:ℝ)+1) hden]
      nlinarith
    linarith
  · rcases le_or_gt s (3/13) with h13 | h13
    · -- `1/5 ≤ s ≤ 3/13`
      have hfs : f s ≤ f ((3:ℝ)/13) := mono hmem (by norm_num) h13
      have hkey : (7:ℝ)/64 < s/(2-s) := by
        rw [lt_div_iff₀ hden]
        nlinarith
      linarith
    · -- `3/13 ≤ s ≤ 1/4`
      have hfs : f s ≤ f ((1:ℝ)/4) := mono hmem (by norm_num) hs4
      have hkey : (1:ℝ)/8 < s/(2-s) := by
        rw [lt_div_iff₀ hden]
        nlinarith
      linarith

/-! ## The exclusion theorem -/

/-- **No fixed point outside `[5/12, 3/7]`** (`H1`), with the exact hypothesis list of the
task brief.  The three hypotheses marked `_` (`f(2/5)`, `f(3/8)`, `f(13/32)`) are carried for
statement compatibility only: the proof below uses the 3-interval additive cover
`[1/3,8/21] ∪ [8/21,11/27] ∪ [11/27,5/12]` and never needs them (see
`no_fixed_outside_min` for the version without them). -/
theorem no_fixed_outside (f : ℝ → ℝ)
    (mono : MonotoneOn f (Set.Icc (0:ℝ) 1))
    (left : ∀ x ∈ Set.Icc (0:ℝ) 1, f (x/(x+1)) = f x / 2)
    (refl : ∀ x ∈ Set.Icc (0:ℝ) 1, f (1-x) = 1 - f x)
    (_h25 : f (2/5) = 3/8) (_h38 : f (3/8) = 5/16)
    (h512 : f (5/12) = 13/32) (_h1332 : f (13/32) = 193/512)
    (h14 : f (1/4) = 1/8) (h313 : f (3/13) = 7/64)
    (hI : ∀ t ∈ Set.Ioo (0:ℝ) (1/14), f (1/2 - t) - (1/2 - t) = t - f (4*t/(1+2*t))/2)
    (hfam : ∀ n : ℕ, 3 ≤ n → f (1/n) = 1/(2:ℝ)^(n-1))
    : ∀ x ∈ Set.Ioo (0:ℝ) (1/2), f x = x → x ∈ Set.Icc (5/12 : ℝ) (3/7) := by
  obtain ⟨h821, h1127, h512', h313', h14'⟩ := cert_values (f := f) left refl
  intro x hx hfix
  obtain ⟨hx0, hxhalf⟩ := hx
  have hxmem : x ∈ Icc (0:ℝ) 1 := ⟨le_of_lt hx0, by linarith⟩
  constructor
  · -- lower bound `5/12 ≤ x`
    by_contra hlt
    have hlt' : x < 5/12 := not_le.mp hlt
    rcases le_or_gt x (1/3) with h3 | h3
    · exact not_fixed_of_le_third (f := f) mono hfam hx0 h3 hfix
    · rcases le_or_gt x (8/21) with h | h
      · have hmono : x ≤ f ((8:ℝ)/21) := by
          rw [← hfix]
          exact mono hxmem (by norm_num) h
        linarith
      · rcases le_or_gt x (11/27) with h' | h'
        · have hmono : x ≤ f ((11:ℝ)/27) := by
            rw [← hfix]
            exact mono hxmem (by norm_num) h'
          linarith
        · have hmono : x ≤ f ((5:ℝ)/12) := by
            rw [← hfix]
            exact mono hxmem (by norm_num) (le_of_lt hlt')
          rw [h512] at hmono
          linarith
  · -- upper bound `x ≤ 3/7`
    by_contra hgt
    have hgt' : 3/7 < x := not_le.mp hgt
    set t : ℝ := 1/2 - x with ht
    have ht0 : 0 < t := by linarith
    have ht14 : t < 1/14 := by linarith
    set s : ℝ := 4*t/(1+2*t) with hs
    have hs0 : 0 < s := by
      rw [hs]
      positivity
    have hs4 : s ≤ 1/4 := by
      rw [hs, div_le_iff₀ (by linarith : (0:ℝ) < 1+2*t)]
      linarith
    have hxt : (1/2 : ℝ) - t = x := by rw [ht]; ring
    have hkey : f s = 2 * t := by
      have h := hI t ⟨ht0, ht14⟩
      rw [hxt, hfix, ← hs] at h
      linarith
    have hs_eq : s * (1 + 2*t) = 4*t := by
      rw [hs]
      field_simp
    have hfs : s/(2-s) = 2 * t := by
      rw [div_eq_iff (by linarith : (2:ℝ) - s ≠ 0)]
      nlinarith
    have := mul_tail (f := f) mono hfam h313 h14 hs0 hs4
    linarith

/-- **No fixed point outside `[5/12, 3/7]`, minimal hypotheses.**  Same statement as
`no_fixed_outside`, but the five endpoint values are derived from the two functional
equations (`cert_values`) instead of being assumed, and the unused hypotheses of the
brief (`f(2/5)`, `f(3/8)`, `f(13/32)`) are dropped. -/
theorem no_fixed_outside_min (f : ℝ → ℝ)
    (mono : MonotoneOn f (Set.Icc (0:ℝ) 1))
    (left : ∀ x ∈ Set.Icc (0:ℝ) 1, f (x/(x+1)) = f x / 2)
    (refl : ∀ x ∈ Set.Icc (0:ℝ) 1, f (1-x) = 1 - f x)
    (hI : ∀ t ∈ Set.Ioo (0:ℝ) (1/14), f (1/2 - t) - (1/2 - t) = t - f (4*t/(1+2*t))/2)
    (hfam : ∀ n : ℕ, 3 ≤ n → f (1/n) = 1/(2:ℝ)^(n-1))
    : ∀ x ∈ Set.Ioo (0:ℝ) (1/2), f x = x → x ∈ Set.Icc (5/12 : ℝ) (3/7) := by
  obtain ⟨h821, h1127, h512', h313', h14'⟩ := cert_values (f := f) left refl
  intro x hx hfix
  obtain ⟨hx0, hxhalf⟩ := hx
  have hxmem : x ∈ Icc (0:ℝ) 1 := ⟨le_of_lt hx0, by linarith⟩
  constructor
  · by_contra hlt
    have hlt' : x < 5/12 := not_le.mp hlt
    rcases le_or_gt x (1/3) with h3 | h3
    · exact not_fixed_of_le_third (f := f) mono hfam hx0 h3 hfix
    · rcases le_or_gt x (8/21) with h | h
      · have hmono : x ≤ f ((8:ℝ)/21) := by
          rw [← hfix]
          exact mono hxmem (by norm_num) h
        linarith
      · rcases le_or_gt x (11/27) with h' | h'
        · have hmono : x ≤ f ((11:ℝ)/27) := by
            rw [← hfix]
            exact mono hxmem (by norm_num) h'
          linarith
        · have hmono : x ≤ f ((5:ℝ)/12) := by
            rw [← hfix]
            exact mono hxmem (by norm_num) (le_of_lt hlt')
          rw [h512'] at hmono
          linarith
  · by_contra hgt
    have hgt' : 3/7 < x := not_le.mp hgt
    set t : ℝ := 1/2 - x with ht
    have ht0 : 0 < t := by linarith
    have ht14 : t < 1/14 := by linarith
    set s : ℝ := 4*t/(1+2*t) with hs
    have hs0 : 0 < s := by
      rw [hs]
      positivity
    have hs4 : s ≤ 1/4 := by
      rw [hs, div_le_iff₀ (by linarith : (0:ℝ) < 1+2*t)]
      linarith
    have hxt : (1/2 : ℝ) - t = x := by rw [ht]; ring
    have hkey : f s = 2 * t := by
      have h := hI t ⟨ht0, ht14⟩
      rw [hxt, hfix, ← hs] at h
      linarith
    have hs_eq : s * (1 + 2*t) = 4*t := by
      rw [hs]
      field_simp
    have hfs : s/(2-s) = 2 * t := by
      rw [div_eq_iff (by linarith : (2:ℝ) - s ≠ 0)]
      nlinarith
    have := mul_tail (f := f) mono hfam h313' h14' hs0 hs4
    linarith

end OMA.A058914H1Excl

-- axiom audit (must list only propext, Classical.choice, Quot.sound)



/-!
# A058914 — basic identities for a solution of Minkowski's two functional equations

For any `f : ℝ → ℝ` satisfying, on `[0,1]` only,

* `left : f (x/(x+1)) = f x / 2`   (`x ∈ [0,1]`),
* `refl : f (1-x) = 1 - f x`       (`x ∈ [0,1]`),

we prove the four elementary identities consumed as hypotheses by the `H1`
exclusion workers:

1. `f_zero`       : `f 0 = 0`;
2. `f_one`        : `f 1 = 1`;
3. `f_inv_nat`    : `f (1/n) = 1/2^(n-1)` for every `n ≥ 2`;
4. `half_scaling` : for `t ∈ (0,1/14)`,
   `f (1/2 - t) - (1/2 - t) = t - f (4t/(1+2t))/2`.

No continuity, no monotonicity, no extra hypotheses: the only inputs are the
two functional equations above.  Kernel-checked: every proof is complete and
uses only `Mathlib`'s standard kernel axioms.
-/

namespace OMA.A058914H1Ids

variable {f : ℝ → ℝ}

/-- `f 0 = 0`: the left equation at `x = 0` reads `f 0 = f 0 / 2`. -/
theorem f_zero (left : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2) :
    f 0 = 0 := by
  have h := left 0 (by norm_num)
  have h0 : (0 : ℝ) / (0 + 1) = 0 := by norm_num
  rw [h0] at h
  linarith

/-- `f 1 = 1`: the reflection equation at `x = 0` reads `f 1 = 1 - f 0`. -/
theorem f_one (left : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2)
    (refl : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) :
    f 1 = 1 := by
  have h := refl 0 (by norm_num)
  rw [f_zero left] at h
  norm_num at h
  exact h

/-- `f (1/n) = 1/2^(n-1)` for `n ≥ 2`, by induction: at `x = 1/(n-1)`,
`x/(x+1) = 1/n`, so the left equation gives `f (1/n) = f (1/(n-1))/2`. -/
theorem f_inv_nat (left : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2)
    (refl : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) :
    ∀ n : ℕ, 2 ≤ n → f (1 / (n : ℝ)) = 1 / (2 : ℝ) ^ (n - 1) := by
  intro n hn
  rw [← one_div_pow]
  induction n, hn using Nat.le_induction with
  | base =>
    -- `f (1/2) = f 1 / 2 = 1/2 = (1/2)^1`
    have h1 : f 1 = 1 := f_one left refl
    have h := left 1 (show (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 by norm_num)
    have harg : (1 : ℝ) / (1 + 1) = 1 / 2 := by norm_num
    rw [harg, h1] at h
    simpa using h
  | succ n hn ih =>
    -- step: `1/n ∈ [0,1]` and `(1/n)/((1/n)+1) = 1/(n+1)`
    have hnpos : (0 : ℝ) < (n : ℝ) := by
      have : (0 : ℕ) < n := by omega
      exact_mod_cast this
    have hx : (1 / (n : ℝ)) ∈ Set.Icc (0 : ℝ) 1 := by
      constructor
      · exact div_nonneg zero_le_one hnpos.le
      · rw [div_le_one hnpos]
        exact_mod_cast (by omega : 1 ≤ n)
    have hmain := left (1 / (n : ℝ)) hx
    have harg : (1 / (n : ℝ)) / (1 / (n : ℝ) + 1) = 1 / ((n : ℝ) + 1) := by
      rw [div_add_one hnpos.ne']
      rw [div_div_div_cancel_right₀ hnpos.ne']
      ring
    rw [harg] at hmain
    -- `hmain : f (1/(n+1)) = f (1/n)/2`
    have hpow : (1 / 2 : ℝ) ^ (n - 1) / 2 = (1 / 2 : ℝ) ^ n := by
      have he : n - 1 + 1 = n := Nat.sub_add_cancel (by omega : 1 ≤ n)
      calc (1 / 2 : ℝ) ^ (n - 1) / 2
          = (1 / 2) * (1 / 2 : ℝ) ^ (n - 1) := by ring
        _ = (1 / 2 : ℝ) ^ (n - 1 + 1) := by rw [pow_succ']
        _ = (1 / 2 : ℝ) ^ n := by rw [he]
    rw [show n + 1 - 1 = n from Nat.succ_sub_one n]
    push_cast
    rw [hmain, ih]
    exact hpow

/-- The `1/2`-scaling identity:
for `t ∈ (0, 1/14)`, `f (1/2 - t) - (1/2 - t) = t - f (4t/(1+2t))/2`.

Proof: put `x = 1/2 - t` and `u = x/(1-x) = (1-2t)/(1+2t)`.  Then `x = u/(1+u)`,
so the left equation gives `f x = f u/2`; and `u = 1 - s` with `s = 4t/(1+2t)`,
so the reflection equation gives `f u = 1 - f s`.  Hence
`f x = (1 - f s)/2` and the claim is pure algebra. -/
theorem half_scaling (left : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (x / (x + 1)) = f x / 2)
    (refl : ∀ x ∈ Set.Icc (0 : ℝ) 1, f (1 - x) = 1 - f x) :
    ∀ t ∈ Set.Ioo (0 : ℝ) (1 / 14),
      f (1 / 2 - t) - (1 / 2 - t) = t - f (4 * t / (1 + 2 * t)) / 2 := by
  intro t ht
  obtain ⟨ht0, ht1⟩ := ht
  -- basic positivity facts
  have hx0 : (0 : ℝ) < 1 / 2 - t := by linarith
  have hx1 : (1 / 2 : ℝ) - t < 1 := by linarith
  have hx : (1 / 2 - t) ∈ Set.Icc (0 : ℝ) 1 := ⟨hx0.le, hx1.le⟩
  have hy0 : (0 : ℝ) < 1 - (1 / 2 - t) := by linarith
  have hspos : (0 : ℝ) < 1 + 2 * t := by linarith
  -- `s = 4t/(1+2t) ∈ [0,1]`
  have hs : (4 * t / (1 + 2 * t)) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg (by linarith) hspos.le
    · rw [div_le_one hspos]
      linarith
  -- `u = x/(1-x) ∈ [0,1]`
  have hu : ((1 / 2 - t) / (1 - (1 / 2 - t))) ∈ Set.Icc (0 : ℝ) 1 := by
    constructor
    · exact div_nonneg hx0.le hy0.le
    · rw [div_le_one hy0]
      linarith
  -- the algebra: `u = (1-2t)/(1+2t)`, `1 + u = 2/(1+2t)`, `u/(1+u) = 1/2 - t`
  have hx_eq : (1 / 2 - t) / (1 - (1 / 2 - t)) = (1 - 2 * t) / (1 + 2 * t) := by
    rw [show (1 : ℝ) - (1 / 2 - t) = (1 + 2 * t) / 2 by ring,
      show (1 / 2 : ℝ) - t = (1 - 2 * t) / 2 by ring]
    rw [div_div_div_cancel_right₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have hratio :
      ((1 / 2 - t) / (1 - (1 / 2 - t))) /
          ((1 / 2 - t) / (1 - (1 / 2 - t)) + 1) = 1 / 2 - t := by
    rw [hx_eq]
    rw [show ((1 : ℝ) - 2 * t) / (1 + 2 * t) + 1 = 2 / (1 + 2 * t) by
      rw [div_add_one hspos.ne']
      ring]
    rw [div_div_div_cancel_right₀ hspos.ne']
    ring
  have hs_eq : (1 : ℝ) - 4 * t / (1 + 2 * t) = (1 - 2 * t) / (1 + 2 * t) := by
    rw [sub_div' hspos.ne']
    ring
  -- `f x = f u / 2` by the left equation at `u`
  have hfu : f (1 / 2 - t) = f ((1 / 2 - t) / (1 - (1 / 2 - t))) / 2 := by
    have h := left _ hu
    rw [hratio] at h
    exact h
  -- `f u = 1 - f s` by the reflection equation at `s`
  have hfs : f ((1 / 2 - t) / (1 - (1 / 2 - t))) = 1 - f (4 * t / (1 + 2 * t)) := by
    have h := refl (4 * t / (1 + 2 * t)) hs
    rw [hs_eq, ← hx_eq] at h
    exact h
  rw [hfu, hfs]
  ring

end OMA.A058914H1Ids



namespace OMA.H1Mono

open Set

noncomputable def A (x : ℝ) : ℝ := x / (x + 1)

noncomputable def RA (x : ℝ) : ℝ := 1 / (1 + x)

lemma one_sub_A {x : ℝ} (hx : x ≠ -1) : 1 - A x = RA x := by
  have h : x + 1 ≠ 0 := fun hh => hx (by linarith)
  unfold A RA
  rw [show (1:ℝ) + x = x + 1 by ring, eq_comm, div_eq_iff h, sub_mul,
    div_mul_cancel₀ _ h, one_mul]
  ring

lemma one_sub_RA {x : ℝ} (hx : x ≠ -1) : 1 - RA x = A x := by
  have h : x + 1 ≠ 0 := fun hh => hx (by linarith)
  unfold A RA
  rw [show (1:ℝ) + x = x + 1 by ring, eq_comm, div_eq_iff h, sub_mul,
    div_mul_cancel₀ _ h, one_mul]
  ring

lemma A_lt_iff {x y : ℝ} (hx : -1 < x) (hy : -1 < y) : A x < A y ↔ x < y := by
  unfold A
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> nlinarith

lemma RA_lt_iff {x y : ℝ} (hx : -1 < x) (hy : -1 < y) : RA y < RA x ↔ x < y := by
  unfold RA
  rw [div_lt_div_iff₀ (by linarith) (by linarith)]
  constructor <;> intro h <;> linarith

lemma A_lt_half {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) : A x < 1/2 := by
  have h : (0:ℝ) < x + 1 := by linarith
  unfold A
  rw [div_lt_iff₀ h]
  linarith

lemma half_lt_RA {x : ℝ} (hx0 : 0 ≤ x) (hx : x < 1) : 1/2 < RA x := by
  have h : (0:ℝ) < 1 + x := by linarith
  unfold RA
  rw [lt_div_iff₀ h]
  linarith

lemma A_lt_self {x : ℝ} (hx : 0 < x) : A x < x := by
  have h : (0:ℝ) < x + 1 := by linarith
  unfold A
  rw [div_lt_iff₀ h]
  nlinarith

lemma A_nonneg {x : ℝ} (hx : 0 ≤ x) : 0 ≤ A x := by
  unfold A
  exact div_nonneg hx (by linarith)

lemma A_le_one {x : ℝ} (hx : 0 ≤ x) : A x ≤ 1 := by
  have h : (0:ℝ) < x + 1 := by linarith
  unfold A
  rw [div_le_one₀ h]
  linarith

lemma RA_nonneg {x : ℝ} (hx : -1 < x) : 0 ≤ RA x := by
  unfold RA
  exact div_nonneg zero_le_one (by linarith)

lemma RA_le_one {x : ℝ} (hx : 0 ≤ x) : RA x ≤ 1 := by
  have h : (0:ℝ) < 1 + x := by linarith
  unfold RA
  rw [div_le_one₀ h]
  linarith

lemma A_strict {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h : x < y) :
    A x < A y :=
  (A_lt_iff (by linarith [hx.1]) (by linarith [hy.1])).mpr h

lemma RA_strict {x y : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hy : y ∈ Icc (0:ℝ) 1) (h : x < y) :
    RA y < RA x :=
  (RA_lt_iff (by linarith [hx.1]) (by linarith [hy.1])).mpr h

noncomputable def X : ℕ → ℕ → ℝ :=
  Nat.rec (motive := fun _ => ℕ → ℝ)
    (fun k => if k = 1 then 1/2 else if k = 0 then 0 else 1)
    (fun n ih k =>
      if Even k then ih (k/2)
      else if k < 2 ^ (n+1) then A (ih k) else RA (ih (2 ^ (n+2) - k)))

lemma X_zero (k : ℕ) : X 0 k = (if k = 1 then (1:ℝ)/2 else if k = 0 then 0 else 1) := rfl

lemma X_succ (n k : ℕ) :
    X (n+1) k = (if Even k then X n (k/2) else if k < 2 ^ (n+1) then A (X n k)
      else RA (X n (2 ^ (n+2) - k))) := rfl

lemma X_two_mul (n i : ℕ) : X (n+1) (2*i) = X n i := by
  rw [X_succ, if_pos (show Even (2*i) from ⟨i, by omega⟩), show 2*i/2 = i by omega]

lemma X_odd_low (n k : ℕ) (h : ¬ Even k) (hk : k < 2^(n+1)) : X (n+1) k = A (X n k) := by
  rw [X_succ, if_neg h, if_pos hk]

lemma X_odd_high (n k : ℕ) (h : ¬ Even k) (hk : 2^(n+1) < k) :
    X (n+1) k = RA (X n (2^(n+2) - k)) := by
  rw [X_succ, if_neg h, if_neg (by omega : ¬ k < 2^(n+1))]

lemma X_zero_val (n : ℕ) : X n 0 = 0 := by
  induction n with
  | zero => rw [X_zero]; norm_num
  | succ n ih => rw [X_succ, if_pos (show Even 0 from ⟨0, rfl⟩)]; exact ih

lemma X_top_val (n : ℕ) : X n (2^(n+1)) = 1 := by
  induction n with
  | zero => rw [X_zero]; norm_num
  | succ n ih =>
    have h : 2^(n+1+1) = 2 * 2^(n+1) := by rw [pow_succ]; ring
    rw [h, X_two_mul]
    exact ih

lemma two_pow (n : ℕ) : 2^(n+2) = 2 * 2^(n+1) := by
  rw [show n+2 = (n+1)+1 by omega, pow_succ]; ring

lemma one_sub_div_eq {D m k : ℝ} (hD : D ≠ 0) (h : m + k = D) : 1 - m/D = k/D := by
  field_simp
  linarith

lemma div_grid_half (x : ℝ) (n : ℕ) : x / (2:ℝ)^(n+1) / 2 = x / (2:ℝ)^(n+2) := by
  have h : (2:ℝ)^(n+2) = 2 * (2:ℝ)^(n+1) := by
    rw [show n+2 = (n+1)+1 by omega, pow_succ]; ring
  rw [h, div_div, mul_comm]

lemma f_zero_eval (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2) : f 0 = 0 := by
  have h := L 0 (by norm_num)
  norm_num at h
  linarith

lemma f_one_eval (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) : f 1 = 1 := by
  have h := S 0 (by norm_num)
  rw [f_zero_eval f L] at h
  norm_num at h
  linarith

lemma f_half_eval (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) : f (1/2) = 1/2 := by
  have h := L 1 (by norm_num)
  have h1 : (1:ℝ)/(1+1) = 1/2 := by norm_num
  rw [h1, f_one_eval f L S] at h
  linarith

lemma f_A (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : f (A y) = f y / 2 := by
  show f (y / (y + 1)) = f y / 2
  exact L y hy

lemma f_RA (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x)
    {y : ℝ} (hy : y ∈ Icc (0:ℝ) 1) : f (RA y) = 1 - f y / 2 := by
  have hAy : A y ∈ Icc (0:ℝ) 1 := ⟨A_nonneg hy.1, A_le_one hy.1⟩
  have h1 : f (1 - A y) = 1 - f (A y) := S (A y) hAy
  have h2 : f (A y) = f y / 2 := f_A f L hy
  rw [one_sub_A (by linarith [hy.1] : y ≠ -1)] at h1
  rw [h1, h2]

theorem grid (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) :
    ∀ n : ℕ,
      X n 0 = 0 ∧ X n (2^(n+1)) = 1 ∧
      (∀ k, k < 2^(n+1) → X n k < X n (k+1)) ∧
      (∀ j, j ≤ 2^(n+1) → X n (2^(n+1) - j) = 1 - X n j) ∧
      (∀ k, k ≤ 2^(n+1) → f (X n k) = (k:ℝ) / (2:ℝ)^(n+1)) ∧
      (∀ k, k ≤ 2^(n+1) → X n k ∈ Icc (0:ℝ) 1) ∧
      (∀ k, k ≤ 2^(n+1) → A (X n k) = X (n+1) k) ∧
      (∀ k, k ≤ 2^(n+1) → RA (X n k) = X (n+1) (2^(n+2) - k)) := by
  intro n
  induction n with
  | zero =>
    have e0 : X 0 0 = 0 := X_zero_val 0
    have e1 : X 0 1 = 1/2 := by rw [X_zero]; norm_num
    have e2 : X 0 2 = 1 := by
      have h : (2:ℕ) = 2^(0+1) := by norm_num
      rw [h]; exact X_top_val 0
    have g0 : X 1 0 = 0 := X_zero_val 1
    have g1 : X 1 1 = A (1/2) := by
      have h : (1:ℕ) < 2^(0+1) := by norm_num
      rw [X_odd_low 0 1 (by decide) h, e1]
    have g2 : X 1 2 = 1/2 := by
      have h : (2:ℕ) = 2*1 := by norm_num
      rw [h, X_two_mul, e1]
    have g3 : X 1 3 = RA (1/2) := by
      have h : (2:ℕ)^(0+1) < 3 := by norm_num
      rw [X_odd_high 0 3 (by decide) h]
      rw [show (2:ℕ)^(0+2) - 3 = 1 by norm_num, e1]
    have g4 : X 1 4 = 1 := by
      have h : (4:ℕ) = 2^(1+1) := by norm_num
      rw [h]; exact X_top_val 1
    refine ⟨e0, e2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k hk
      have hk2 : k < 2 := by simpa using hk
      interval_cases k
      · show X 0 0 < X 0 1
        rw [e0, e1]; norm_num
      · show X 0 1 < X 0 2
        rw [e1, e2]; norm_num
    · intro j hj
      have hj2 : j ≤ 2 := by simpa using hj
      interval_cases j
      · show X 0 2 = 1 - X 0 0
        rw [e2, e0]; norm_num
      · show X 0 1 = 1 - X 0 1
        rw [e1]; norm_num
      · show X 0 0 = 1 - X 0 2
        rw [e0, e2]; norm_num
    · intro k hk
      have hk2 : k ≤ 2 := by simpa using hk
      interval_cases k
      · rw [e0, f_zero_eval f L]; norm_num
      · rw [e1, f_half_eval f L S]; norm_num
      · rw [e2, f_one_eval f L S]; norm_num
    · intro k hk
      have hk2 : k ≤ 2 := by simpa using hk
      interval_cases k
      · show X 0 0 ∈ Icc (0:ℝ) 1
        rw [e0]; norm_num
      · show X 0 1 ∈ Icc (0:ℝ) 1
        rw [e1]; norm_num
      · show X 0 2 ∈ Icc (0:ℝ) 1
        rw [e2]; norm_num
    · intro k hk
      have hk2 : k ≤ 2 := by simpa using hk
      interval_cases k
      · show A (X 0 0) = X 1 0
        rw [e0, g0]; norm_num [A]
      · show A (X 0 1) = X 1 1
        rw [e1, g1]
      · show A (X 0 2) = X 1 2
        rw [e2, g2]; norm_num [A]
    · intro k hk
      have hk2 : k ≤ 2 := by simpa using hk
      interval_cases k
      · show RA (X 0 0) = X 1 4
        rw [e0, g4]; norm_num [RA]
      · show RA (X 0 1) = X 1 3
        rw [e1, g3]
      · show RA (X 0 2) = X 1 2
        rw [e2, g2]; norm_num [RA]
  | succ n ih =>
    obtain ⟨ih0, ihTop, ihSorted, ihRefl, ihVal, ihBnd, ihA, ihRA⟩ := ih
    have hM : 2^(n+2) = 2 * 2^(n+1) := two_pow n
    have hM2 : 2^(n+3) = 2 * 2^(n+2) := two_pow (n+1)
    have hpow : (0:ℕ) < 2^n := by positivity
    have hp0 : 2^(n+1) = 2 * 2^n := by rw [pow_succ]; ring
    have hAform : ∀ j, j ≤ 2^(n+1) → X (n+1) j = A (X n j) := fun j hj => (ihA j hj).symm
    have hRAform : ∀ j, 2^(n+1) ≤ j → j ≤ 2^(n+2) →
        X (n+1) j = RA (X n (2^(n+2) - j)) := by
      intro j h1 h2
      have hle : 2^(n+2) - j ≤ 2^(n+1) := by omega
      have h := (ihRA (2^(n+2) - j) hle).symm
      rwa [show 2^(n+2) - (2^(n+2) - j) = j by omega] at h
    have hmono : ∀ j, j ≤ 2^(n+1) → ∀ i, i ≤ j → X n i ≤ X n j := by
      intro j
      induction j with
      | zero => intro hj i hi; rw [Nat.le_zero.mp hi]
      | succ j ihj =>
        intro hj i hi
        rcases Nat.eq_or_lt_of_le hi with h | h
        · rw [h]
        · exact le_trans (ihj (by omega) i (by omega)) (le_of_lt (ihSorted j (by omega)))
    have ha0 : X (n+1) 0 = 0 := by
      rw [X_succ, if_pos (show Even 0 from ⟨0, rfl⟩)]
      exact ih0
    have haT : X (n+1) (2^(n+2)) = 1 := by
      rw [hM, X_two_mul]
      exact ihTop
    have hb : ∀ k, k < 2^(n+2) → X (n+1) k < X (n+1) (k+1) := by
      intro k hk
      rcases le_or_gt (k+1) (2^(n+1)) with hA | hA
      · have hk1 : k < 2^(n+1) := lt_of_lt_of_le (Nat.lt_succ_self k) hA
        rw [hAform k hk1.le, hAform (k+1) hA]
        exact A_strict (ihBnd k hk1.le) (ihBnd (k+1) hA) (ihSorted k hk1)
      · have hkN : 2^(n+1) ≤ k := Nat.lt_succ_iff.mp hA
        have hkM : k + 1 ≤ 2^(n+2) := Nat.succ_le_iff.mpr hk
        have hb1 : 2^(n+2) - k ≤ 2^(n+1) := by omega
        have hb2 : 2^(n+2) - (k+1) < 2^(n+1) := by omega
        rw [hRAform k hkN (le_of_lt hk), hRAform (k+1) hA.le hkM]
        have hs : X n (2^(n+2) - (k+1)) < X n (2^(n+2) - k) := by
          have hss := ihSorted (2^(n+2) - (k+1)) hb2
          rwa [show 2^(n+2) - (k+1) + 1 = 2^(n+2) - k by omega] at hss
        exact RA_strict (ihBnd (2^(n+2) - (k+1)) hb2.le) (ihBnd (2^(n+2) - k) hb1) hs
    have hd : ∀ j, j ≤ 2^(n+2) → X (n+1) (2^(n+2) - j) = 1 - X (n+1) j := by
      intro j hj
      rcases le_or_gt j (2^(n+1)) with h | h
      · rw [hAform j h, hRAform (2^(n+2) - j) (by omega) (by omega),
          show 2^(n+2) - (2^(n+2) - j) = j by omega]
        exact (one_sub_A (by linarith [(ihBnd j h).1] : X n j ≠ -1)).symm
      · rw [hRAform j (by omega) (by omega), hAform (2^(n+2) - j) (by omega)]
        exact (one_sub_RA
          (by linarith [(ihBnd (2^(n+2) - j) (by omega)).1] : X n (2^(n+2) - j) ≠ -1)).symm
    have he : ∀ k, k ≤ 2^(n+2) → f (X (n+1) k) = (k:ℝ) / (2:ℝ)^(n+2) := by
      intro k hk
      rcases eq_or_lt_of_le hk with hMk | hMk
      · subst k
        rw [haT, f_one_eval f L S]
        push_cast
        rw [div_self (by positivity : ((2:ℝ)^(n+2)) ≠ 0)]
      · rcases Nat.eq_zero_or_pos k with h0 | hpos
        · subst k
          rw [ha0, f_zero_eval f L]
          norm_num
        · rcases le_or_gt k (2^(n+1)) with hle | hgt
          · rw [hAform k hle, f_A f L (ihBnd k hle), ihVal k hle, div_grid_half]
          · have hmN : 2^(n+2) - k ≤ 2^(n+1) := by omega
            rw [hRAform k (by omega) (by omega), f_RA f L S (ihBnd (2^(n+2) - k) hmN),
              ihVal (2^(n+2) - k) hmN, div_grid_half]
            refine one_sub_div_eq (by positivity : ((2:ℝ)^(n+2)) ≠ 0) ?_
            have hc : ((2^(n+2) - k : ℕ) : ℝ) = (2:ℝ)^(n+2) - (k:ℝ) := by
              rw [Nat.cast_sub (by omega : k ≤ 2^(n+2))]
              push_cast
              ring
            rw [hc]; ring
    have hmono' : ∀ j, j ≤ 2^(n+2) → ∀ i, i ≤ j → X (n+1) i ≤ X (n+1) j := by
      intro j
      induction j with
      | zero => intro hj i hi; rw [Nat.le_zero.mp hi]
      | succ j ihj =>
        intro hj i hi
        rcases Nat.eq_or_lt_of_le hi with h | h
        · rw [h]
        · exact le_trans (ihj (by omega) i (by omega)) (le_of_lt (hb j (by omega)))
    have hg : ∀ k, k ≤ 2^(n+2) → X (n+1) k ∈ Icc (0:ℝ) 1 := by
      intro k hk
      have h1 : X (n+1) 0 ≤ X (n+1) k := hmono' k hk 0 (by omega)
      have h2 : X (n+1) k ≤ X (n+1) (2^(n+2)) := hmono' (2^(n+2)) le_rfl k hk
      rw [ha0] at h1
      rw [haT] at h2
      exact ⟨h1, h2⟩
    have hh : ∀ k, k ≤ 2^(n+2) → A (X (n+1) k) = X (n+2) k := by
      intro k hk
      rcases Nat.even_or_odd k with hev | hod
      · obtain ⟨i, rfl⟩ := hev
        have h1 : X (n+1) (2*i) = X n i := X_two_mul n i
        have h2 : X (n+2) (2*i) = X (n+1) i := X_two_mul (n+1) i
        rw [show i + i = 2*i by omega, h1, h2, ihA i (by omega)]
      · have hodd : ¬ Even k := Nat.not_even_iff_odd.mpr hod
        have hk' : k < 2^(n+2) := by
          rcases lt_or_eq_of_le hk with h | h
          · exact h
          · exfalso
            rw [h] at hodd
            exact hodd ⟨2^(n+1), by omega⟩
        have h1 : X (n+2) k = A (X (n+1) k) := X_odd_low (n+1) k hodd hk'
        rw [h1]
    have hi : ∀ k, k ≤ 2^(n+2) → RA (X (n+1) k) = X (n+2) (2^(n+3) - k) := by
      intro k hk
      rcases Nat.even_or_odd k with hev | hod
      · obtain ⟨i, rfl⟩ := hev
        have h1 : X (n+1) (2*i) = X n i := X_two_mul n i
        have h2 : X (n+2) (2^(n+3) - 2*i) = X (n+1) (2^(n+2) - i) := by
          rw [show 2^(n+3) - 2*i = 2 * (2^(n+2) - i) by omega]
          exact X_two_mul (n+1) (2^(n+2) - i)
        rw [show i + i = 2*i by omega, h1, ihRA i (by omega), h2]
      · have hodd : ¬ Even k := Nat.not_even_iff_odd.mpr hod
        have hodd2 : ¬ Even (2^(n+3) - k) := by
          intro he'
          obtain ⟨r, hr⟩ := hod
          obtain ⟨s, hs⟩ := he'
          omega
        have hklt : k < 2^(n+2) := by
          rcases lt_or_eq_of_le hk with h | h
          · exact h
          · exfalso
            rw [h] at hodd
            exact hodd ⟨2^(n+1), by omega⟩
        have hgt : 2^(n+2) < 2^(n+3) - k := by
          rw [hM2]
          omega
        have h1 : X (n+2) (2^(n+3) - k) = RA (X (n+1) (2^(n+3) - (2^(n+3) - k))) :=
          X_odd_high (n+1) (2^(n+3) - k) hodd2 hgt
        rw [h1, show 2^(n+3) - (2^(n+3) - k) = k by omega]
    exact ⟨ha0, haT, hb, hd, he, hg, hh, hi⟩


/-! ## Extraction from `grid` -/

lemma X_step (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) (n k : ℕ) (hk : k < 2^(n+1)) :
    X n k < X n (k+1) := by
  obtain ⟨-, -, hstep, -⟩ := grid f L S n
  exact hstep k hk

lemma X_val (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) (n k : ℕ) (hk : k ≤ 2^(n+1)) :
    f (X n k) = (k:ℝ) / (2:ℝ)^(n+1) := by
  obtain ⟨-, -, -, -, hval, -⟩ := grid f L S n
  exact hval k hk

lemma X_mem (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) (n k : ℕ) (hk : k ≤ 2^(n+1)) :
    X n k ∈ Icc (0:ℝ) 1 := by
  obtain ⟨-, -, -, -, -, hmem, -⟩ := grid f L S n
  exact hmem k hk

lemma X_A (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) (n k : ℕ) (hk : k ≤ 2^(n+1)) :
    A (X n k) = X (n+1) k := by
  obtain ⟨-, -, -, -, -, -, hA, -⟩ := grid f L S n
  exact hA k hk

lemma X_refl (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) (n j : ℕ) (hj : j ≤ 2^(n+1)) :
    X n (2^(n+1) - j) = 1 - X n j := by
  obtain ⟨-, -, -, hrefl, -⟩ := grid f L S n
  exact hrefl j hj

lemma X_mono (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) (n : ℕ) :
    ∀ k l, l ≤ 2^(n+1) → k < l → X n k < X n l := by
  intro k l
  induction l with
  | zero => intro _ hk; omega
  | succ l ih =>
    intro hl hk
    rcases Nat.lt_succ_iff_lt_or_eq.mp hk with h | h
    · exact lt_trans (ih (by omega) h) (X_step f L S n l (by omega))
    · rw [h]
      exact X_step f L S n l (by omega)

/-! ## Nesting of the grids -/

lemma X_nest (n m k : ℕ) : X (n+m) (2^m * k) = X n k := by
  induction m with
  | zero => simp
  | succ m ih =>
    have h1 : n + (m+1) = (n+m)+1 := by omega
    rw [h1, show 2^(m+1) * k = 2 * (2^m * k) by rw [pow_succ]; ring, X_two_mul, ih]

/-! ## Every rational in (0,1) is a grid point -/

lemma two_pow_le_succ (n : ℕ) : (2:ℕ)^(n+1) ≤ 2^((n+1)+1) :=
  Nat.pow_le_pow_right (by norm_num) (by omega)

lemma cover_rat (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) :
    ∀ s : ℕ, ∀ a b : ℕ, a + b = s → 0 < a → 0 < b →
      ∃ n k, k ≤ 2^(n+1) ∧ X n k = (a:ℝ)/((a:ℝ)+(b:ℝ)) := by
  intro s
  induction s using Nat.strong_induction_on with
  | _ s ih =>
    intro a b hab ha hb
    rcases lt_trichotomy a b with h | h | h
    · -- a < b : x = A (a/(a+(b-a)))
      have hb' : 0 < b - a := by omega
      have hlt : a + (b - a) < s := by omega
      obtain ⟨n, k, hk, hX⟩ := ih (a + (b-a)) hlt a (b-a) rfl ha hb'
      refine ⟨n+1, k, ?_, ?_⟩
      · have := two_pow_le_succ n; omega
      · rw [← X_A f L S n k hk, hX, A]
        have hbR : ((b - a : ℕ) : ℝ) = (b:ℝ) - (a:ℝ) := by rw [Nat.cast_sub (by omega)]
        have hden : (a:ℝ) + ((b-a:ℕ):ℝ) = (b:ℝ) := by rw [hbR]; ring
        have hb0 : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
        have hab0 : (0:ℝ) < (a:ℝ) + (b:ℝ) := by
          have : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha
          linarith
        rw [hden]
        field_simp
    · -- a = b : x = 1/2
      refine ⟨0, 1, by norm_num, ?_⟩
      have h01 : X 0 1 = (1:ℝ)/2 := by rw [X_zero]; norm_num
      have key : (a:ℝ)/((a:ℝ)+(a:ℝ)) = 1/2 := by
        have ha0 : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha
        field_simp
        norm_num
      rw [h01, ← h]
      exact key.symm
    · -- b < a : x = 1 - A (b/(b+(a-b)))
      have ha' : 0 < a - b := by omega
      have hlt : b + (a-b) < s := by omega
      obtain ⟨n, k, hk, hX⟩ := ih (b + (a-b)) hlt b (a-b) rfl hb ha'
      refine ⟨n+1, 2^((n+1)+1) - k, ?_, ?_⟩
      · have := two_pow_le_succ n; omega
      · rw [X_refl f L S (n+1) k (by have := two_pow_le_succ n; omega),
            ← X_A f L S n k hk, hX, A]
        have haR : ((a - b : ℕ) : ℝ) = (a:ℝ) - (b:ℝ) := by rw [Nat.cast_sub (by omega)]
        have hden : (b:ℝ) + ((a-b:ℕ):ℝ) = (a:ℝ) := by rw [haR]; ring
        have hb0 : (0:ℝ) < (b:ℝ) := by exact_mod_cast hb
        have ha0 : (0:ℝ) < (a:ℝ) := by exact_mod_cast ha
        have hab0 : (0:ℝ) < (a:ℝ) + (b:ℝ) := by linarith
        rw [hden]
        field_simp
        ring


/-! ## Rationals as grid points, and strict increase on the grid union -/

lemma rat_frac (r : ℚ) (h0 : (0:ℚ) < r) (h1 : r < 1) :
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ (a:ℝ)/((a:ℝ)+(b:ℝ)) = (r:ℝ) := by
  have hden : (0:ℚ) < (r.den : ℚ) := by exact_mod_cast r.pos
  have hnumQ : (0:ℚ) < (r.num : ℚ) := by
    have h : (0:ℚ) < (r.num : ℚ) / (r.den : ℚ) := by rwa [Rat.num_div_den]
    exact (div_pos_iff_of_pos_right hden).mp h
  have hltQ : (r.num : ℚ) < (r.den : ℚ) := by
    have h := h1
    rw [← Rat.num_div_den r] at h
    rwa [div_lt_one hden] at h
  have hnum0 : (0:ℤ) < r.num := by exact_mod_cast hnumQ
  have hnumlt : r.num < (r.den : ℤ) := by exact_mod_cast hltQ
  refine ⟨r.num.toNat, r.den - r.num.toNat, ?_, ?_, ?_⟩
  · omega
  · omega
  · have ha : ((r.num.toNat : ℕ) : ℝ) = (r.num : ℝ) := by
      rw [← Int.cast_natCast]
      congr 1
      omega
    have hb : ((r.den - r.num.toNat : ℕ) : ℝ) = (r.den : ℝ) - ((r.num.toNat : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega)]
    rw [hb, ha, show (r.num : ℝ) + ((r.den : ℝ) - (r.num : ℝ)) = (r.den : ℝ) by ring]
    have hqd : ((r.num : ℚ) / (r.den : ℚ) : ℚ) = r := Rat.num_div_den r
    have hR : (r.num : ℝ) / (r.den : ℝ) = (r : ℝ) := by
      have := congrArg (fun q : ℚ => (q : ℝ)) hqd
      push_cast at this
      exact this
    exact hR

lemma rat_grid (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) (r : ℚ) (h0 : (0:ℚ) < r) (h1 : r < 1) :
    ∃ n k, k ≤ 2^(n+1) ∧ X n k = (r:ℝ) := by
  obtain ⟨a, b, ha, hb, heq⟩ := rat_frac r h0 h1
  obtain ⟨n, k, hk, hX⟩ := cover_rat f L S (a+b) a b rfl ha hb
  exact ⟨n, k, hk, by rw [hX, heq]⟩

lemma S_strict_aux (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) (n k l : ℕ) (hk : k ≤ 2^(n+1))
    (hl : l ≤ 2^(n+1)) (h : X n k < X n l) : f (X n k) < f (X n l) := by
  have hkl : k < l := by
    rcases lt_trichotomy k l with h' | h' | h'
    · exact h'
    · rw [h'] at h; exact absurd h (lt_irrefl _)
    · exact absurd (X_mono f L S n l k hk h') (not_lt.mpr (le_of_lt h))
  rw [X_val f L S n k hk, X_val f L S n l hl]
  have hpow : (0:ℝ) < (2:ℝ)^(n+1) := by positivity
  have hcast : (k:ℝ) < (l:ℝ) := by exact_mod_cast hkl
  exact div_lt_div_of_pos_right hcast hpow

lemma S_strict (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) {u v : ℝ}
    (hu : ∃ n k, k ≤ 2^(n+1) ∧ X n k = u)
    (hv : ∃ n k, k ≤ 2^(n+1) ∧ X n k = v) (h : u < v) : f u < f v := by
  obtain ⟨n1, k1, hk1, rfl⟩ := hu
  obtain ⟨n2, k2, hk2, rfl⟩ := hv
  have hn1 : n1 ≤ max n1 n2 := le_max_left _ _
  have hn2 : n2 ≤ max n1 n2 := le_max_right _ _
  set p := max n1 n2 with hp
  have e1 : X p (2^(p-n1) * k1) = X n1 k1 := by
    have h' : X (n1 + (p - n1)) (2^(p-n1) * k1) = X n1 k1 := X_nest n1 (p-n1) k1
    rwa [show n1 + (p - n1) = p by omega] at h'
  have e2 : X p (2^(p-n2) * k2) = X n2 k2 := by
    have h' : X (n2 + (p - n2)) (2^(p-n2) * k2) = X n2 k2 := X_nest n2 (p-n2) k2
    rwa [show n2 + (p - n2) = p by omega] at h'
  have b1 : 2^(p-n1) * k1 ≤ 2^(p+1) := by
    have hle : 2^(p-n1) * k1 ≤ 2^(p-n1) * 2^(n1+1) := Nat.mul_le_mul_left _ hk1
    have he : 2^(p-n1) * 2^(n1+1) = 2^(p+1) := by
      rw [← pow_add]
      congr 1
      omega
    omega
  have b2 : 2^(p-n2) * k2 ≤ 2^(p+1) := by
    have hle : 2^(p-n2) * k2 ≤ 2^(p-n2) * 2^(n2+1) := Nat.mul_le_mul_left _ hk2
    have he : 2^(p-n2) * 2^(n2+1) = 2^(p+1) := by
      rw [← pow_add]
      congr 1
      omega
    omega
  have hlt : X p (2^(p-n1) * k1) < X p (2^(p-n2) * k2) := by
    rw [e1, e2]
    exact h
  have := S_strict_aux f L S p (2^(p-n1) * k1) (2^(p-n2) * k2) b1 b2 hlt
  rw [e1, e2] at this
  exact this


/-! ## Density of the grid union and the analytic finish -/

lemma closure_rat_Ioo_right (y : ℝ) (hy : 0 < y) :
    closure (Set.range (fun r : ℚ => (r:ℝ)) ∩ Set.Ioo (0:ℝ) y) = Set.Icc (0:ℝ) y := by
  have hsub : Set.Ioo (0:ℝ) y ⊆ closure (Set.range (fun r : ℚ => (r:ℝ)) ∩ Set.Ioo (0:ℝ) y) := by
    intro x hx
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨v, hvQ, hvU⟩ := Dense.exists_mem_open (Rat.denseRange_cast (𝕜 := ℝ))
      (hU.inter isOpen_Ioo) ⟨x, hxU, hx⟩
    exact ⟨v, hvU.1, hvQ, hvU.2⟩
  apply Set.Subset.antisymm
  · rw [← closure_Ioo (show (0:ℝ) ≠ y by linarith)]
    exact closure_mono Set.inter_subset_right
  · calc Set.Icc (0:ℝ) y = closure (Set.Ioo (0:ℝ) y) := (closure_Ioo (by linarith)).symm
      _ ⊆ closure (closure _) := closure_mono hsub
      _ = _ := closure_closure

lemma closure_rat_Ioo_left (y : ℝ) (hy : y < 1) :
    closure (Set.range (fun r : ℚ => (r:ℝ)) ∩ Set.Ioo y 1) = Set.Icc y 1 := by
  have hsub : Set.Ioo y 1 ⊆ closure (Set.range (fun r : ℚ => (r:ℝ)) ∩ Set.Ioo y 1) := by
    intro x hx
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨v, hvQ, hvU⟩ := Dense.exists_mem_open (Rat.denseRange_cast (𝕜 := ℝ))
      (hU.inter isOpen_Ioo) ⟨x, hxU, hx⟩
    exact ⟨v, hvU.1, hvQ, hvU.2⟩
  apply Set.Subset.antisymm
  · rw [← closure_Ioo (show y ≠ 1 by linarith)]
    exact closure_mono Set.inter_subset_right
  · calc Set.Icc y 1 = closure (Set.Ioo y 1) := (closure_Ioo (by linarith)).symm
      _ ⊆ closure (closure _) := closure_mono hsub
      _ = _ := closure_closure

lemma f_zero_grid (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) : f 0 = 0 := by
  have h := X_val f L S 1 0 (by norm_num)
  rw [X_zero_val] at h
  simpa using h

lemma f_nonneg_grid (f : ℝ → ℝ) (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) {y : ℝ}
    (hyS : ∃ n k, k ≤ 2^(n+1) ∧ X n k = y) : 0 ≤ f y := by
  obtain ⟨n, k, hk, rfl⟩ := hyS
  rw [X_val f L S n k hk]
  positivity

lemma le_of_le_grid (f : ℝ → ℝ) (hcont : ContinuousOn f (Set.Icc (0:ℝ) 1))
    (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) {y : ℝ}
    (hyS : ∃ n k, k ≤ 2^(n+1) ∧ X n k = y) (hy1 : y ≤ 1) (hy0 : 0 < y) :
    ∀ x ∈ Set.Icc (0:ℝ) y, f x ≤ f y := by
  intro x hx
  set s := Set.range (fun r : ℚ => (r:ℝ)) ∩ Set.Ioo (0:ℝ) y with hs
  have hsub : s ⊆ Set.Icc (0:ℝ) 1 := by
    intro z hz
    exact ⟨le_of_lt hz.2.1, le_trans (le_of_lt hz.2.2) hy1⟩
  have hMaps : Set.MapsTo f s (Set.Iic (f y)) := by
    intro z hz
    obtain ⟨r, rfl⟩ := hz.1
    have hz' : (0:ℝ) < (r:ℝ) ∧ (r:ℝ) < y := hz.2
    have hr0 : (0:ℚ) < r := by exact_mod_cast hz'.1
    have hr1 : r < 1 := by
      have h1 : (r:ℝ) < 1 := lt_of_lt_of_le hz'.2 hy1
      exact_mod_cast h1
    have hgrid : ∃ n k, k ≤ 2^(n+1) ∧ X n k = (r:ℝ) := rat_grid f L S r hr0 hr1
    exact le_of_lt (S_strict f L S hgrid hyS hz'.2)
  have hxcl : x ∈ closure s := by
    rw [show s = Set.range (fun r : ℚ => (r:ℝ)) ∩ Set.Ioo (0:ℝ) y from rfl,
      closure_rat_Ioo_right y hy0]
    exact hx
  have hcont' : ∀ z ∈ closure s, ContinuousWithinAt f s z := by
    intro z hz
    have hzmem : z ∈ Set.Icc (0:ℝ) 1 := by
      have hz' : z ∈ Set.Icc (0:ℝ) y := by
        rw [← closure_rat_Ioo_right y hy0]
        exact hz
      exact ⟨hz'.1, le_trans hz'.2 hy1⟩
    exact (hcont z hzmem).mono hsub
  have hfinal : f x ∈ closure (Set.Iic (f y)) := hMaps.closure_of_continuousWithinAt hcont' hxcl
  rwa [closure_Iic] at hfinal

lemma grid_le_of_le (f : ℝ → ℝ) (hcont : ContinuousOn f (Set.Icc (0:ℝ) 1))
    (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) {y : ℝ}
    (hyS : ∃ n k, k ≤ 2^(n+1) ∧ X n k = y) (hy0 : 0 ≤ y) (hy1 : y < 1) :
    ∀ x ∈ Set.Icc y 1, f y ≤ f x := by
  intro x hx
  set s := Set.range (fun r : ℚ => (r:ℝ)) ∩ Set.Ioo y 1 with hs
  have hsub : s ⊆ Set.Icc (0:ℝ) 1 := by
    intro z hz
    exact ⟨le_trans hy0 (le_of_lt hz.2.1), le_of_lt hz.2.2⟩
  have hMaps : Set.MapsTo f s (Set.Ici (f y)) := by
    intro z hz
    obtain ⟨r, rfl⟩ := hz.1
    have hz' : y < (r:ℝ) ∧ (r:ℝ) < 1 := hz.2
    have hr0 : (0:ℚ) < r := by
      have h1 : (0:ℝ) < (r:ℝ) := lt_of_le_of_lt hy0 hz'.1
      exact_mod_cast h1
    have hr1 : r < 1 := by exact_mod_cast hz'.2
    have hgrid : ∃ n k, k ≤ 2^(n+1) ∧ X n k = (r:ℝ) := rat_grid f L S r hr0 hr1
    exact le_of_lt (S_strict f L S hyS hgrid hz'.1)
  have hxcl : x ∈ closure s := by
    rw [show s = Set.range (fun r : ℚ => (r:ℝ)) ∩ Set.Ioo y 1 from rfl,
      closure_rat_Ioo_left y hy1]
    exact hx
  have hcont' : ∀ z ∈ closure s, ContinuousWithinAt f s z := by
    intro z hz
    have hzmem : z ∈ Set.Icc (0:ℝ) 1 := by
      have hz' : z ∈ Set.Icc y 1 := by
        rw [← closure_rat_Ioo_left y hy1]
        exact hz
      exact ⟨le_trans hy0 hz'.1, hz'.2⟩
    exact (hcont z hzmem).mono hsub
  have hfinal : f x ∈ closure (Set.Ici (f y)) := hMaps.closure_of_continuousWithinAt hcont' hxcl
  rwa [closure_Ici] at hfinal

theorem mono_solution (f : ℝ → ℝ) (hcont : ContinuousOn f (Set.Icc (0:ℝ) 1))
    (L : ∀ x ∈ Icc (0:ℝ) 1, f (x/(x+1)) = f x/2)
    (S : ∀ x ∈ Icc (0:ℝ) 1, f (1-x) = 1 - f x) :
    MonotoneOn f (Set.Icc (0:ℝ) 1) := by
  intro x hx y hy hxy
  rcases eq_or_lt_of_le hxy with h | h
  · rw [h]
  · have hne : (Set.Ioo x y).Nonempty := Set.nonempty_Ioo.mpr h
    obtain ⟨v, hvQ, hvU⟩ := Dense.exists_mem_open (Rat.denseRange_cast (𝕜 := ℝ)) isOpen_Ioo hne
    obtain ⟨r, rfl⟩ := hvQ
    have hxr : x < (r:ℝ) := hvU.1
    have hry : (r:ℝ) < y := hvU.2
    have hr0 : (0:ℚ) < r := by exact_mod_cast (lt_of_le_of_lt hx.1 hxr)
    have hr1 : r < 1 := by exact_mod_cast (lt_of_lt_of_le hry hy.2)
    have hgrid : ∃ n k, k ≤ 2^(n+1) ∧ X n k = (r:ℝ) := rat_grid f L S r hr0 hr1
    have hle1 : (r:ℝ) ≤ 1 := le_of_lt (lt_of_lt_of_le hry hy.2)
    have hge0 : (0:ℝ) < (r:ℝ) := lt_of_le_of_lt hx.1 hxr
    have hstep1 : f x ≤ f (r:ℝ) :=
      le_of_le_grid f hcont L S hgrid hle1 hge0 x ⟨hx.1, le_of_lt hxr⟩
    have hstep2 : f (r:ℝ) ≤ f y :=
      grid_le_of_le f hcont L S hgrid (le_of_lt hge0) (lt_of_lt_of_le hry hy.2) y
        ⟨le_of_lt hry, hy.2⟩
    exact le_trans hstep1 hstep2

end OMA.H1Mono

/-- Every continuous solution of Minkowski's two functional equations has all its
fixed points in `(0,1/2)` inside `[5/12, 3/7]`. -/
theorem OMA.solution : OMA.R_oeis_a058914_R1_H2_R1.H1 := by
  intro f hcont left refl x hx hxirr hfix
  exact OMA.A058914H1Excl.no_fixed_outside_min f
    (OMA.H1Mono.mono_solution f hcont left refl) left refl
    (fun t ht => OMA.A058914H1Ids.half_scaling left refl t ht)
    (fun n hn => OMA.A058914H1Ids.f_inv_nat left refl n (by omega))
    x hx hfix
