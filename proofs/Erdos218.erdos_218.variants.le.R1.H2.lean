import OMAReductions.R_Erdos218_erdos_218_variants_le_R1
import Mathlib

/-!
# Erdős Problem 218 — near-ties of consecutive prime gaps have density zero, split at `⌈(log(b+2))^(4/3)⌉`

This file proves, with **no unproved hypothesis**, the merged step
`Erdos218.erdos_218.variants.le.R1.H2`:

`OMA.solution : OMA.R_Erdos218_erdos_218_variants_le_R1.H2`, i.e.
`#{n < N : |primeGap (n+1) - primeGap n| ≤ sqrt (log N)} / N → 0`
(the square root of the natural logarithm).

The merged reduction `reductions/Erdos218.erdos_218.variants.le.R1.lean` (`R1`, by
@perturbedmuffin) carries the catalogue target `Erdos218.erdos_218.variants.le` to
`H1 -> H2 -> target`, where `H1` is the clipped gap-difference mean and `H2` is exactly the
near-tie statement proved here. The split of `H2` at the height `Y(b) = ⌈(log (b+2))^(4/3)⌉`
and the uniform prime-triple sieve plan are @perturbedmuffin's (merged `R1` docstring and
erdosproblems.com forum thread #1853); the AP-case Selberg argument reused as the template for
the general-offset port is from `proofs/Erdos218.erdos_218.variants.ge.R1.H2.lean`
(@carterleffen).

The two halves of `H2`, both proved here, are:

* bounded near-ties (both gaps at most `Y(b)`): the bounded-range uniform upper-bound
  prime-triple sieve for the offsets `(0, a, a+c)` with `1 ≤ a, c ≤ (log x)^(4/3)` and
  `|a-c| ≤ sqrt(log x)`, in the `ε b` shape the density squeeze consumes
  (`H1_unconditional`, section 15);
* near-ties with **at least one gap larger** than `Y(b)`: density zero by telescoping + Markov,
  `Y(b) * #(gaps > Y(b)) ≤ ∑_{n<b} primeGap n ≤ p_b`, and `p_b ≤ 18 b log b`, so
  `p_b/Y(b) ≤ 18 b/(log b)^(1/3) = o(b)`; the two neighbouring positions `n` and `n+1` give the
  factor `2` (`H2_proof`).

The strip count: there are `≤ Y(b)·(2 sqrt(log b) + 1) = O((log b)^(11/6))` offset pairs
`(a,c)` with `a,c ≤ Y(b)` and `|a-c| ≤ sqrt(log b)`, and the per-offset sieve bound is
`#(TripleSetOff b a c) ≤ C · b (log log b)^3 / (log b)^2`, so the sieve half is
`O((log b)^(11/6) · b (log log b)^3 / (log b)^2) = b (log log b)^3/(log b)^(1/6) = o(b)`.
The height `(log x)^(4/3)` leaves the margin `(log x)^(1/6)` below the critical height
`(log x)^(3/2)`; `(log x)^2` is above that critical height and is insufficient.

The problem is Erdős #218 (erdosproblems.com/218).
-/

namespace OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1

open Filter Finset
open scoped Topology

/-! ## The split height `Y(b) = ⌈(log (b+2))^(4/3)⌉` -/

/-- The split height `Y(b) = ⌈(log (b+2))^(4/3)⌉` (written out; the linter allows only the `H`
definitions). The `+2` keeps the logarithm positive at `b = 0, 1`, irrelevant eventually. -/
theorem one_le_Ythr (b : ℕ) : 1 ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) := by
  have hlog : 0 < Real.log ((b : ℝ) + 2) := Real.log_pos (by linarith)
  have hpow : 0 < (Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3) := Real.rpow_pos_of_pos hlog _
  have hc : 0 < Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) := Nat.ceil_pos.mpr hpow
  omega

theorem log_rpow_le_Ythr {b : ℕ} (hb : 1 ≤ b) :
    (Real.log (b : ℝ)) ^ ((4 : ℝ) / 3) ≤ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hlog : 0 ≤ Real.log (b : ℝ) := Real.log_nonneg hb1
  have hmono : Real.log (b : ℝ) ≤ Real.log ((b : ℝ) + 2) := by
    apply Real.log_le_log (by linarith)
    linarith
  have hpow : (Real.log (b : ℝ)) ^ ((4 : ℝ) / 3) ≤ (Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3) :=
    Real.rpow_le_rpow hlog hmono (by norm_num)
  exact hpow.trans (Nat.le_ceil _)

/- ## The two halves -/

open Classical in
/-- Sieve half: near-ties in which both gaps are at most the split height have density zero.
This is the bounded-range uniform upper-bound prime-triple sieve for the offsets `(0,a,a+b)`, in
the `ε b` shape the density squeeze consumes. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
    (((Finset.range b).filter (fun n =>
      (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧ primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)))).card : ℝ) ≤ ε * b

open Classical in
/-- Telescoping half: near-ties with at least one gap larger than the split height have density
zero. Proved unconditionally in this file. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
    (((Finset.range b).filter (fun n =>
      (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card : ℝ) ≤ ε * b

/- ## Partition of the near-tie set at the split height -/

open Classical in
lemma card_near_ties_split (b : ℕ) :
    ((Finset.range b).filter (fun n => (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))))).card
      = ((Finset.range b).filter (fun n =>
          (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧ primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)))).card
        + ((Finset.range b).filter (fun n =>
          (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card := by
  have hU : (Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧ primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)))
      ∪ (Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))
      = (Finset.range b).filter (fun n => (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ)))) := by
    ext n
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union]
    constructor
    · rintro (⟨h1, h2, _⟩ | ⟨h1, h2, _⟩)
      · exact ⟨h1, h2⟩
      · exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩
      by_cases h : primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧ primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3))
      · exact Or.inl ⟨h1, h2, h.1, h.2⟩
      · have hY : Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1) := by
          by_contra hc
          simp only [not_or, not_lt] at hc
          exact h ⟨hc.1, hc.2⟩
        exact Or.inr ⟨h1, h2, hY⟩
  have hD : Disjoint ((Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧ primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3))))
      ((Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))) := by
    rw [Finset.disjoint_left]
    intro n h1 h2
    simp only [Finset.mem_filter] at h1 h2
    omega
  rw [← hU, Finset.card_union_of_disjoint hD]

/- ## Telescoping: the first `b` gaps sum to `p_b - p_0` -/

lemma nth_prime_mono : Monotone (Nat.nth Nat.Prime) :=
  Nat.nth_monotone Nat.infinite_setOfPred_prime

lemma sum_primeGap (b : ℕ) :
    ∑ n ∈ Finset.range b, primeGap n = Nat.nth Nat.Prime b - Nat.nth Nat.Prime 0 := by
  induction b with
  | zero => simp
  | succ b ih =>
    rw [Finset.sum_range_succ, ih]
    have h1 : Nat.nth Nat.Prime b ≤ Nat.nth Nat.Prime (b + 1) := nth_prime_mono (Nat.le_succ b)
    have h0 : Nat.nth Nat.Prime 0 ≤ Nat.nth Nat.Prime b := nth_prime_mono (Nat.zero_le b)
    unfold primeGap
    omega

lemma sum_primeGap_cast (b : ℕ) :
    ∑ n ∈ Finset.range b, (primeGap n : ℝ) = (Nat.nth Nat.Prime b : ℝ) - Nat.nth Nat.Prime 0 := by
  have h0 : Nat.nth Nat.Prime 0 ≤ Nat.nth Nat.Prime b := nth_prime_mono (Nat.zero_le b)
  rw [← Nat.cast_sub h0, ← sum_primeGap b]
  push_cast
  rfl

/- ## Markov step: large gaps carry the gap sum -/

lemma card_mul_le_sum_primeGap (Y b : ℕ) :
    Y * ((Finset.range b).filter fun n => Y < primeGap n).card
      ≤ ∑ n ∈ Finset.range b, primeGap n := by
  have h1 : ∑ n ∈ (Finset.range b).filter (fun n => Y < primeGap n), Y
      ≤ ∑ n ∈ (Finset.range b).filter (fun n => Y < primeGap n), primeGap n := by
    refine Finset.sum_le_sum fun n hn => ?_
    simp only [Finset.mem_filter] at hn
    omega
  have h2 : ∑ n ∈ (Finset.range b).filter (fun n => Y < primeGap n), primeGap n
      ≤ ∑ n ∈ Finset.range b, primeGap n :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => Nat.zero_le _
  calc Y * ((Finset.range b).filter fun n => Y < primeGap n).card
      = ∑ n ∈ (Finset.range b).filter (fun n => Y < primeGap n), Y := by
        rw [Finset.sum_const, smul_eq_mul, mul_comm]
    _ ≤ _ := h1.trans h2

/-- Markov step, real form: `#(n < b : Y < primeGap n) ≤ p_b / Y`. -/
lemma card_large_gap_le_div (Y b : ℕ) (hY : 0 < Y) :
    (((Finset.range b).filter fun n => Y < primeGap n).card : ℝ)
      ≤ (Nat.nth Nat.Prime b : ℝ) / Y := by
  have hY0 : (0 : ℝ) < Y := by exact_mod_cast hY
  have hcast : (Y : ℝ) * (((Finset.range b).filter fun n => Y < primeGap n).card : ℝ)
      ≤ ((∑ n ∈ Finset.range b, primeGap n : ℕ) : ℝ) := by
    exact_mod_cast card_mul_le_sum_primeGap Y b
  have hsum : ((∑ n ∈ Finset.range b, primeGap n : ℕ) : ℝ)
      = (Nat.nth Nat.Prime b : ℝ) - Nat.nth Nat.Prime 0 := by
    push_cast
    exact sum_primeGap_cast b
  rw [hsum] at hcast
  have hnonneg : (0 : ℝ) ≤ (Nat.nth Nat.Prime 0 : ℝ) := Nat.cast_nonneg _
  rw [le_div_iff₀ hY0]
  linarith

/-- The shifted Markov bound for the right endpoint of the pair: positions `n < b` with a large
`primeGap (n+1)` are counted by `#{n < b+1 : Y < primeGap n} ≤ p_{b+1}/Y`. -/
lemma card_large_gap_succ_le_div (Y b : ℕ) (hY : 0 < Y) :
    (((Finset.range b).filter fun n => Y < primeGap (n + 1)).card : ℝ)
      ≤ (Nat.nth Nat.Prime (b + 1) : ℝ) / Y := by
  have hcard : ((Finset.range b).filter fun n => Y < primeGap (n + 1)).card
      ≤ ((Finset.range (b + 1)).filter fun n => Y < primeGap n).card := by
    have hsub : ((Finset.range b).filter fun n => Y < primeGap (n + 1)).image (fun n => n + 1)
        ⊆ ((Finset.range (b + 1)).filter fun n => Y < primeGap n) := by
      intro m hm
      simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_range] at hm ⊢
      obtain ⟨n, hn, rfl⟩ := hm
      exact ⟨by omega, hn.2⟩
    calc ((Finset.range b).filter fun n => Y < primeGap (n + 1)).card
        = (((Finset.range b).filter fun n => Y < primeGap (n + 1)).image
            (fun n => n + 1)).card := by
          rw [Finset.card_image_of_injective]
          intro x y hxy
          exact Nat.succ.inj hxy
      _ ≤ _ := Finset.card_le_card hsub
  exact (Nat.cast_le.mpr hcard).trans (card_large_gap_le_div Y (b + 1) hY)

/- ## Chebyshev: `p_N ≤ 18 N log N` for `N ≥ 3` -/

theorem nth_prime_le (N : ℕ) (hN : 3 ≤ N) :
    (Nat.nth Nat.Prime N : ℝ) ≤ 18 * N * Real.log N := by
  set X := Nat.nth Nat.Prime N with hX
  have hX4 : 4 ≤ X := by have := Nat.add_two_le_nth_prime N; omega
  have hpi : Nat.primeCounting X = N + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime N
  have hcheb := Chebyshev.pi_ge X
  rw [hpi] at hcheb
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX4r : (4 : ℝ) ≤ X := by exact_mod_cast hX4
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlX0 : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (X : ℝ) * Real.log 2 - Real.log (X + 1) ≤ (N + 1) * Real.log X := by
    rw [div_le_iff₀ hlX0] at hcheb; push_cast at hcheb; linarith
  have hl1 : Real.log ((X : ℝ) + 1) ≤ 2 * Real.log X := by
    have : (X : ℝ) + 1 ≤ (X : ℝ) ^ 2 := by nlinarith
    calc Real.log ((X : ℝ) + 1) ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log (by positivity) this
      _ = 2 * Real.log X := by rw [Real.log_pow]; push_cast; ring
  have h1 : (X : ℝ) * Real.log 2 ≤ (2 * N + 2) * Real.log X := by nlinarith
  have hsX : Real.log X ≤ 2 * Real.sqrt X := by
    have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
    have := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt hX0.le] at this
    linarith
  have hsq : Real.sqrt X ≤ 6 * N := by
    have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
    have hXs : (X : ℝ) = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0.le).symm
    have : Real.sqrt X * Real.sqrt X * 0.69 ≤ (2 * N + 2) * (2 * Real.sqrt X) := by
      rw [← hXs]
      calc (X : ℝ) * 0.69 ≤ X * Real.log 2 := by nlinarith
        _ ≤ (2 * N + 2) * Real.log X := h1
        _ ≤ (2 * N + 2) * (2 * Real.sqrt X) := by gcongr
    nlinarith
  have hXN : (X : ℝ) ≤ 36 * (N : ℝ) ^ 2 := by
    have := Real.mul_self_sqrt hX0.le
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  have hlN : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]; have := Real.exp_one_lt_d9; linarith
  have hlogX : Real.log X ≤ 6 * Real.log N := by
    have hNN : (36 : ℝ) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 6 := by
      have h3 : (81 : ℝ) ≤ (N : ℝ) ^ 4 := by
        have : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        nlinarith
      have : (N : ℝ) ^ 6 = (N : ℝ) ^ 4 * (N : ℝ) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (N : ℝ)]
    calc Real.log X ≤ Real.log ((N : ℝ) ^ 6) := Real.log_le_log hX0 (hXN.trans hNN)
      _ = 6 * Real.log N := by rw [Real.log_pow]; push_cast; ring
  have h2 : (X : ℝ) * 0.69 ≤ (2 * N + 2) * (6 * Real.log N) := by
    calc (X : ℝ) * 0.69 ≤ X * Real.log 2 := by nlinarith
      _ ≤ (2 * N + 2) * Real.log X := h1
      _ ≤ (2 * N + 2) * (6 * Real.log N) := by gcongr
  nlinarith

/- ## The telescoping half, proved -/

/-- Key ratio estimate: with `m = (log b)^(1/3)`, the large-near-tie count is
`≤ p_b/Y + p_{b+1}/Y ≤ 18 b log b/(m log b) + 72 b log b/(m log b) = 90 b/m ≤ ε b`. -/
lemma H2_proof : H2 := by
  classical
  unfold H2
  intro ε hε
  have hlogtop : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [hlogtop.eventually (eventually_ge_atTop (((90 : ℝ) / ε) ^ (3 : ℕ))),
    eventually_ge_atTop 3] with b hlog hb3
  have hb3' : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb3
  have hbpos : (0 : ℝ) < (b : ℝ) := by linarith
  have hL0 : 0 < Real.log (b : ℝ) := Real.log_pos (by linarith)
  have hL0' : 0 ≤ Real.log (b : ℝ) := hL0.le
  set m : ℝ := Real.log (b : ℝ) ^ ((1 : ℝ) / 3) with hm
  have hm0 : 0 < m := by
    rw [hm]; exact Real.rpow_pos_of_pos hL0 _
  have hm3 : m ^ 3 = Real.log (b : ℝ) := by
    rw [hm, ← Real.rpow_natCast, ← Real.rpow_mul hL0']
    norm_num
  have h90 : (90 : ℝ) ≤ ε * m := by
    have h0 : (0 : ℝ) ≤ (90 : ℝ) / ε := by positivity
    have hstep : (((90 : ℝ) / ε) ^ (3 : ℕ) : ℝ) ≤ m ^ 3 := by rw [hm3]; exact hlog
    have hcube : ((((90 : ℝ) / ε) ^ (3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3))
        ≤ ((m ^ 3 : ℝ) ^ ((1 : ℝ) / 3)) :=
      Real.rpow_le_rpow (by positivity) hstep (by norm_num)
    have e1 : ((((90 : ℝ) / ε) ^ (3 : ℕ) : ℝ) ^ ((1 : ℝ) / 3)) = (90 : ℝ) / ε := by
      rw [show (((90 : ℝ) / ε) ^ (3 : ℕ) : ℝ) = ((90 : ℝ) / ε) ^ (3 : ℝ) from
        (Real.rpow_natCast _ 3).symm]
      rw [← Real.rpow_mul h0]
      norm_num
    have e2 : ((m ^ 3 : ℝ) ^ ((1 : ℝ) / 3)) = m := by
      rw [show (m ^ 3 : ℝ) = m ^ (3 : ℝ) from (Real.rpow_natCast _ 3).symm]
      rw [← Real.rpow_mul hm0.le]
      norm_num
    have h13 : (90 : ℝ) / ε ≤ m := by
      rw [e1, e2] at hcube
      exact hcube
    have hmul : ε * ((90 : ℝ) / ε) ≤ ε * m := mul_le_mul_of_nonneg_left h13 hε.le
    have heq : ε * ((90 : ℝ) / ε) = 90 := by field_simp
    linarith
  have hYpos : (0 : ℝ) < (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) := by exact_mod_cast one_le_Ythr b
  have hYL : (Real.log (b : ℝ)) ^ ((4 : ℝ) / 3) ≤ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) := log_rpow_le_Ythr (by omega)
  have hsplit : (Real.log (b : ℝ)) ^ ((4 : ℝ) / 3) = m * Real.log (b : ℝ) := by
    rw [show (4 : ℝ) / 3 = (1 : ℝ) / 3 + 1 by norm_num, Real.rpow_add hL0, Real.rpow_one]
  have hlogb1 : Real.log ((b : ℝ) + 1) ≤ 2 * Real.log (b : ℝ) := by
    have hb2 : (2 : ℝ) ≤ (b : ℝ) := by linarith
    have hle : (b : ℝ) + 1 ≤ (b : ℝ) ^ 2 := by nlinarith
    calc Real.log ((b : ℝ) + 1) ≤ Real.log ((b : ℝ) ^ 2) :=
          Real.log_le_log (by linarith) hle
      _ = 2 * Real.log (b : ℝ) := by rw [Real.log_pow]; push_cast; ring
  have hb1le : (b : ℝ) + 1 ≤ 2 * (b : ℝ) := by linarith
  have hpb : (Nat.nth Nat.Prime b : ℝ) ≤ 18 * (b : ℝ) * Real.log (b : ℝ) := nth_prime_le b hb3
  have hpb1 : (Nat.nth Nat.Prime (b + 1) : ℝ)
      ≤ 18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1) := by
    have := nth_prime_le (b + 1) (by omega)
    push_cast at this ⊢
    exact this
  -- union bound: the large half is contained in the union of the two one-sided Markov sets
  have hunion : ((Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card
      ≤ ((Finset.range b).filter fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n).card
        + ((Finset.range b).filter fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)).card := by
    have hsub : (Finset.range b).filter (fun n =>
          (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))
        ⊆ (Finset.range b).filter (fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n)
          ∪ (Finset.range b).filter (fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)) := by
      intro n hn
      simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_union] at hn ⊢
      rcases hn.2.2 with h | h
      · exact Or.inl ⟨hn.1, h⟩
      · exact Or.inr ⟨hn.1, h⟩
    calc ((Finset.range b).filter (fun n =>
          (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card
        ≤ ((Finset.range b).filter (fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n)
            ∪ (Finset.range b).filter (fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1))).card :=
          Finset.card_le_card hsub
      _ ≤ _ := Finset.card_union_le _ _
  have hA : (((Finset.range b).filter fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n).card : ℝ)
      ≤ (Nat.nth Nat.Prime b : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) :=
    card_large_gap_le_div (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3))) b (one_le_Ythr b)
  have hB : (((Finset.range b).filter fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)).card : ℝ)
      ≤ (Nat.nth Nat.Prime (b + 1) : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) :=
    card_large_gap_succ_le_div (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3))) b (one_le_Ythr b)
  have hb1pos : (0 : ℝ) < (b : ℝ) + 1 := by linarith
  have hbound : (((Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card : ℝ)
      ≤ 90 * (b : ℝ) / m := by
    have h1 : (((Finset.range b).filter (fun n =>
          (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card : ℝ)
        ≤ (Nat.nth Nat.Prime b : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ)
          + (Nat.nth Nat.Prime (b + 1) : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) := by
      have hcast : (((Finset.range b).filter (fun n =>
            (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card : ℝ)
          ≤ (((Finset.range b).filter fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n).card : ℝ)
            + (((Finset.range b).filter fun n => Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)).card : ℝ) := by
        exact_mod_cast hunion
      linarith
    have h2 : (Nat.nth Nat.Prime b : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ)
        ≤ (18 * (b : ℝ) * Real.log (b : ℝ)) / (m * Real.log (b : ℝ)) := by
      have hb0 : (0 : ℝ) ≤ (b : ℝ) := by positivity
      refine div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hb0) hL0') hpb (mul_pos hm0 hL0) ?_
      rw [← hsplit]
      exact hYL
    have h3 : (Nat.nth Nat.Prime (b + 1) : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ)
        ≤ (18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1)) / (m * Real.log (b : ℝ)) := by
      have hb1n : (0 : ℝ) ≤ (b : ℝ) + 1 := by linarith
      have hlb1n : (0 : ℝ) ≤ Real.log ((b : ℝ) + 1) := Real.log_nonneg (by linarith)
      refine div_le_div₀ (mul_nonneg (mul_nonneg (by norm_num) hb1n) hlb1n) hpb1 (mul_pos hm0 hL0) ?_
      rw [← hsplit]
      exact hYL
    have h4 : (18 * (b : ℝ) * Real.log (b : ℝ)) / (m * Real.log (b : ℝ))
        = 18 * (b : ℝ) / m := by
      field_simp
    have h5 : (18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1)) / (m * Real.log (b : ℝ))
        ≤ 72 * (b : ℝ) / m := by
      rw [div_le_div_iff₀ (mul_pos hm0 hL0) hm0]
      have hlogb1' : 0 ≤ Real.log ((b : ℝ) + 1) := Real.log_nonneg (by linarith)
      have hA : 18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1)
          ≤ 72 * (b : ℝ) * Real.log (b : ℝ) := by
        have hstep1 : 18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1)
            ≤ 18 * (2 * (b : ℝ)) * Real.log ((b : ℝ) + 1) := by
          apply mul_le_mul_of_nonneg_right _ hlogb1'
          nlinarith [hb1le]
        have hstep2 : 18 * (2 * (b : ℝ)) * Real.log ((b : ℝ) + 1)
            ≤ 18 * (2 * (b : ℝ)) * (2 * Real.log (b : ℝ)) := by
          apply mul_le_mul_of_nonneg_left hlogb1
          positivity
        calc 18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1)
            ≤ 18 * (2 * (b : ℝ)) * Real.log ((b : ℝ) + 1) := hstep1
          _ ≤ 18 * (2 * (b : ℝ)) * (2 * Real.log (b : ℝ)) := hstep2
          _ = 72 * (b : ℝ) * Real.log (b : ℝ) := by ring
      calc 18 * ((b : ℝ) + 1) * Real.log ((b : ℝ) + 1) * m
          ≤ (72 * (b : ℝ) * Real.log (b : ℝ)) * m :=
            mul_le_mul_of_nonneg_right hA hm0.le
        _ = 72 * (b : ℝ) * (m * Real.log (b : ℝ)) := by ring
    calc (((Finset.range b).filter (fun n =>
          (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card : ℝ)
        ≤ (Nat.nth Nat.Prime b : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ)
          + (Nat.nth Nat.Prime (b + 1) : ℝ) / (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) : ℝ) := h1
      _ ≤ 18 * (b : ℝ) / m + 72 * (b : ℝ) / m := by
          have h4' : (18 * (b : ℝ) * Real.log (b : ℝ)) / (m * Real.log (b : ℝ))
              = 18 * (b : ℝ) / m := h4
          linarith
      _ = 90 * (b : ℝ) / m := by ring
  have hfinal : 90 * (b : ℝ) / m ≤ ε * (b : ℝ) := by
    rw [div_le_iff₀ hm0]
    nlinarith [h90, hbpos]
  exact hbound.trans hfinal

/- ## The near-tie density statement from the two halves -/

open Classical in
/-- The `ε b` cardinal shape of the two halves gives the `Tendsto ... (𝓝 0)` of the step. -/
lemma tendsto_near_tie_of_eventually_card_le
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      (((Finset.range b).filter (fun n => (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))))).card : ℝ) ≤ ε * b) :
    Tendsto (fun N : ℕ =>
      (((Finset.range N).filter (fun n => (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (N : ℝ))))).card : ℝ) / N) atTop (𝓝 0) := by
  rw [tendsto_order]
  constructor
  · intro a ha
    filter_upwards with b
    exact lt_of_lt_of_le ha (div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  · intro a ha
    filter_upwards [h (a / 2) (by linarith), eventually_ge_atTop 1] with b hb hb1
    have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast hb1
    rw [div_lt_iff₀ hb0]
    calc (((Finset.range b).filter (fun n => (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))))).card : ℝ)
        ≤ a / 2 * b := hb
      _ < a * (b : ℝ) := by nlinarith

/-- **The reduction.** Near-tie density zero follows from the sieve half and the large-gap
half. -/
theorem near_tie_density_zero (h1 : H1) (h2 : H2) :
    OMA.R_Erdos218_erdos_218_variants_le_R1.H2 := by
  classical
  unfold OMA.R_Erdos218_erdos_218_variants_le_R1.H2
  refine tendsto_near_tie_of_eventually_card_le ?_
  intro ε hε
  unfold H1 at h1
  unfold H2 at h2
  filter_upwards [h1 (ε / 2) (by linarith), h2 (ε / 2) (by linarith)] with b hb1 hb2
  rw [card_near_ties_split b]
  have hsum : ((((Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧ primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)))).card : ℝ)
      + (((Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧ (Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap n ∨ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) < primeGap (n + 1)))).card : ℝ))
      ≤ ε / 2 * b + ε / 2 * b := add_le_add hb1 hb2
  push_cast at hsum ⊢
  linarith

/-- **The reduction with the telescoping half discharged**: only the sieve half `H1` remains.
The large-gap half `H2` is proved unconditionally inside this file. -/
theorem main_of_sieve (h1 : H1) : OMA.R_Erdos218_erdos_218_variants_le_R1.H2 :=
  near_tie_density_zero h1 H2_proof

/-- **The reduction.** -/
theorem main : H1 → H2 → OMA.R_Erdos218_erdos_218_variants_le_R1.H2 :=
  fun h1 h2 => near_tie_density_zero h1 h2

end OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1


/-! ## Sieve infrastructure (reused Mertens/Selberg core, ported to general offsets)

The `OMALib.Mertens` / `OMALib.Sieve` core below is reused from @senamakel's Romanoff proof
`proofs/Erdos16.erdos_16.variant.romanoff.R1.H1.lean` (PR 2471), through @ivillar's
`proofs/BalancedPrimes.balanced_primes.R1.H2.lean`; the AP-case Selberg template for the
general-offset port is @carterleffen's `proofs/Erdos218.erdos_218.variants.ge.R1.H2.lean`.  The
general-offset local densities, the singular-product `G`-bound, the sieve port and the whole
near-tie reduction are this file's own work.

Architecture:
1. `OMALib.Mertens` and the core of `OMALib.Sieve` (`selberg_residue_level`, `selbergG_ge_rankin`),
   reused from @senamakel's `proofs/Erdos16.erdos_16.variant.romanoff.R1.H1.lean` (PR 2471), through
   @ivillar's `proofs/BalancedPrimes.balanced_primes.R1.H2.lean`.
2. Three-dimensional Selberg upper-bound sieve for general-offset prime triples `(p, p + a, p + a + c)`:
   for all `1 ≤ a, 1 ≤ c` and every `x ≥ 2`,
   `#{p ≤ x : p, p + a, p + a + c prime} ≤ C * (x / (log x)^3) * ∏_{p ∣ 6ac(a+c), p > 3} (1 + 3 / p)`.
3. Elementary averaging of the singular product:
   `∑_{1 ≤ d ≤ D} ∏_{p ∣ d, p > 3} (1 + 3 / p) ≤ exp 3 * D`.
4. Chebyshev upper bound on the `N`-th prime (`p_N < 18 * N * log N` for large `N`) via
   Mathlib's `Chebyshev.psi_ge` and `Chebyshev.psi_le_primeCounting_mul_log`, plus a tail cut at
   the split height `Y(b)`. Combining the tail cut with the summed sieve bound yields the
   near-tie density-zero statement `H2`; the tail half is `H2_proof` below.
-/

open scoped Classical

namespace OMALib.Mertens

open Real Finset

theorem log_factorial_eq_sum (N : ℕ) :
    Real.log (N.factorial : ℝ) =
      ∑ p ∈ Nat.primesLE N, ((N.factorial.factorization p : ℕ) : ℝ) * Real.log p := by
  rw [Real.log_nat_eq_sum_factorization]
  apply Finsupp.sum_of_support_subset
  · intro p hp
    rw [Nat.support_factorization, Nat.mem_primeFactors] at hp
    rw [Nat.mem_primesLE]
    exact ⟨(Nat.Prime.dvd_factorial hp.1).1 hp.2.1, hp.1⟩
  · intro p _
    simp

theorem div_le_factorization_factorial {p : ℕ} (hp : p.Prime) (N : ℕ) :
    N / p ≤ N.factorial.factorization p := by
  rcases lt_or_ge N p with h | h
  · simp [Nat.div_eq_of_lt h]
  rw [Nat.factorization_factorial hp (Nat.lt_add_one (Nat.log p N))]
  have h1 : 1 ∈ Ico 1 (Nat.log p N + 1) := by
    simp only [mem_Ico, le_refl, true_and]
    have := Nat.log_pos hp.one_lt h
    omega
  have := Finset.single_le_sum (f := fun i => N / p ^ i) (fun i _ => Nat.zero_le _) h1
  simpa using this

theorem real_div_sub_one_le_nat_div (N p : ℕ) (hp : 0 < p) :
    (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
  have h := Nat.lt_div_mul_add (a := N) hp
  have hp' : (0 : ℝ) < p := by exact_mod_cast hp
  have h2 : (N : ℝ) < ((N / p : ℕ) : ℝ) * p + p := by exact_mod_cast h
  rw [div_sub_one hp'.ne', div_le_iff₀ hp']
  linarith

theorem log_factorial_le (N : ℕ) : Real.log (N.factorial : ℝ) ≤ N * Real.log N := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  rw [← Real.log_pow]
  apply Real.log_le_log (by exact_mod_cast Nat.factorial_pos N)
  exact_mod_cast Nat.factorial_le_pow N

theorem log_factorial_ge (N : ℕ) : N * Real.log N - N ≤ Real.log (N.factorial : ℝ) := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp
  have h := Real.pow_div_factorial_le_exp (N : ℝ) (Nat.cast_nonneg N) N
  have hf : (0 : ℝ) < N.factorial := by exact_mod_cast Nat.factorial_pos N
  have hNp : (0 : ℝ) < (N : ℝ) ^ N := by positivity
  have h2 := Real.log_le_log (by positivity) h
  rw [Real.log_exp, Real.log_div hNp.ne' hf.ne', Real.log_pow] at h2
  linarith


theorem summable_log_div_mul_sub_one :
    Summable (fun n : ℕ => Real.log n / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hs : Summable (fun n : ℕ => 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by norm_num)).mul_left 4
  refine Summable.of_nonneg_of_le (fun n => ?_) (fun n => ?_) hs
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      apply div_nonneg (Real.log_nonneg (by linarith))
      nlinarith
  · rcases Nat.lt_or_ge n 2 with h | h
    · interval_cases n <;> simp
    · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
      have hn : (0 : ℝ) < n := by linarith
      have hlog : Real.log n ≤ (n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2) :=
        Real.log_le_rpow_div hn.le (by norm_num)
      have hsq : (n : ℝ) ^ (1 / 2 : ℝ) * (n : ℝ) ^ (3 / 2 : ℝ) = n * n := by
        rw [← Real.rpow_add hn]; norm_num; ring
      have hpos : 0 < (n : ℝ) ^ (3 / 2 : ℝ) := Real.rpow_pos_of_pos hn _
      have hden : (n : ℝ) * n / 2 ≤ (n : ℝ) * ((n : ℝ) - 1) := by nlinarith
      have hden0 : 0 < (n : ℝ) * n / 2 := by positivity
      calc Real.log n / ((n : ℝ) * ((n : ℝ) - 1))
          ≤ Real.log n / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_left (Real.log_nonneg (by linarith)) hden0 hden
        _ ≤ ((n : ℝ) ^ (1 / 2 : ℝ) / (1 / 2)) / ((n : ℝ) * n / 2) :=
            div_le_div_of_nonneg_right hlog hden0.le
        _ = 4 * ((n : ℝ) ^ (3 / 2 : ℝ))⁻¹ := by
            rw [← hsq]; field_simp; ring

/-- Mertens' first theorem, upper half, over the naturals. -/
theorem sum_log_div_le_nat (N : ℕ) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4 := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · simp only [Nat.primesLE_zero, Finset.sum_empty, Nat.cast_zero, Real.log_zero, zero_add]
    exact Real.log_nonneg (by norm_num)
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) ≤ Real.log (N.factorial : ℝ) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_right _ hl
    calc (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := real_div_sub_one_le_nat_div N p hpp.pos
      _ ≤ _ := by exact_mod_cast div_le_factorization_factorial hpp N
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p - 1) =
      N * ∑ p ∈ Nat.primesLE N, Real.log p / p - Chebyshev.theta N := by
    rw [Chebyshev.theta_eq_sum_primesLE_log, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro p _
    ring
  have hth := Chebyshev.theta_le_log4_mul_x (Nat.cast_nonneg N : (0 : ℝ) ≤ N)
  have hf := log_factorial_le N
  rw [hsplit] at key
  have : (N : ℝ) * ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ N * (Real.log N + Real.log 4) := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr

/-- The convergent sum over primes of `log p / (p (p - 1))`, which bounds the contribution of
higher prime powers in Legendre's formula. -/
noncomputable def primePowerConst : ℝ := ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

theorem sum_log_div_mul_sub_one_le (s : Finset ℕ) :
    ∑ p ∈ s, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) ≤ primePowerConst := by
  apply summable_log_div_mul_sub_one.sum_le_tsum s
  intro n _
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n <;> simp
  · have h2 : (2 : ℝ) ≤ n := by exact_mod_cast h
    apply div_nonneg (Real.log_nonneg (by linarith))
    nlinarith

/-- Mertens' first theorem, lower half, over the naturals. -/
theorem sum_log_div_ge_nat (N : ℕ) :
    Real.log N - 1 - primePowerConst ≤ ∑ p ∈ Nat.primesLE N, Real.log p / p := by
  rcases Nat.eq_zero_or_pos N with rfl | hN
  · have := sum_log_div_mul_sub_one_le ∅
    simp at this ⊢
    linarith
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have key : Real.log (N.factorial : ℝ) ≤
      ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [log_factorial_eq_sum]
    apply Finset.sum_le_sum
    intro p hp
    have hpp := (Nat.mem_primesLE.mp hp).2
    have hl : 0 ≤ Real.log p := Real.log_nonneg (by exact_mod_cast hpp.one_lt.le)
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hpp.two_le
    rw [mul_comm]
    apply mul_le_mul_of_nonneg_left _ hl
    have h1 : ((N.factorial.factorization p : ℕ) : ℝ) ≤ ((N / (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.factorization_factorial_le_div_pred hpp N
    have h2 : ((N / (p - 1) : ℕ) : ℝ) ≤ (N : ℝ) / ((p - 1 : ℕ) : ℝ) := Nat.cast_div_le
    have h3 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      rw [Nat.cast_sub hpp.one_lt.le]; simp
    rw [h3] at h2
    have h4 : (N : ℝ) / ((p : ℝ) - 1) = (N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    linarith
  have hsplit : ∑ p ∈ Nat.primesLE N, Real.log p * ((N : ℝ) / p + N / ((p : ℝ) * ((p : ℝ) - 1))) =
      N * (∑ p ∈ Nat.primesLE N, Real.log p / p +
        ∑ p ∈ Nat.primesLE N, Real.log p / ((p : ℝ) * ((p : ℝ) - 1))) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro p _
    ring
  rw [hsplit] at key
  have hK := sum_log_div_mul_sub_one_le (Nat.primesLE N)
  have hf := log_factorial_ge N
  have : (N : ℝ) * (Real.log N - 1 - primePowerConst) ≤ N * ∑ p ∈ Nat.primesLE N, Real.log p / p := by
    nlinarith
  exact le_of_mul_le_mul_left this hNr


theorem primePowerConst_nonneg : 0 ≤ primePowerConst := by
  have := sum_log_div_mul_sub_one_le ∅
  simpa using this

/-- The constant in Mertens' first theorem proved here. -/
noncomputable def mertens1Const : ℝ := Real.log 4 + 1 + primePowerConst

theorem abs_sum_log_div_sub_log_le_nat (N : ℕ) :
    |∑ p ∈ Nat.primesLE N, Real.log p / p - Real.log N| ≤ mertens1Const := by
  have h1 := sum_log_div_le_nat N
  have h2 := sum_log_div_ge_nat N
  have h3 := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  rw [abs_le]; unfold mertens1Const; constructor <;> linarith

theorem log_le_log_floor_add (x : ℝ) (hx : 1 ≤ x) :
    Real.log ⌊x⌋₊ ≤ Real.log x ∧ Real.log x ≤ Real.log ⌊x⌋₊ + Real.log 2 := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.one_le_floor_iff _ |>.mpr hx
  have hN : (1 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN1
  have hle : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
  have hlt : x < ⌊x⌋₊ + 1 := Nat.lt_floor_add_one x
  constructor
  · exact Real.log_le_log (by linarith) hle
  · rw [← Real.log_mul (by linarith) (by norm_num)]
    apply Real.log_le_log (by linarith)
    linarith

theorem sum_succ_eq (N : ℕ) (f : ℕ → ℝ) :
    ∑ p ∈ Nat.primesLE (N + 1), f p =
      (∑ p ∈ Nat.primesLE N, f p) + if (N + 1).Prime then f (N + 1) else 0 := by
  rw [Nat.primesLE_succ]
  split_ifs with h
  · rw [Finset.sum_insert, add_comm]
    intro hm
    have := (Nat.mem_primesLE.mp hm).1
    omega
  · simp

theorem recip_step (N : ℕ) :
    (∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p) - ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p =
      ((∑ p ∈ Nat.primesLE (N + 1), Real.log p / p) - ∑ p ∈ Nat.primesLE N, Real.log p / p) /
        Real.log ((N + 1 : ℕ) : ℝ) := by
  rw [sum_succ_eq, sum_succ_eq]
  split_ifs with h
  · have hl : 0 < Real.log ((N + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast h.one_lt)
    field_simp
    ring
  · simp


/-- Elementary comparison of `log b - log a` with `(b - a) / b`, for `0 < a ≤ b ≤ a + 1`. -/
theorem abs_log_sub_log_sub_le {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (hb1 : b ≤ a + 1) :
    |(b - a) / b - (Real.log b - Real.log a)| ≤ 1 / a - 1 / b := by
  have hb : 0 < b := by linarith
  have hq : 0 < b / a := div_pos hb ha
  have hlog : Real.log b - Real.log a = Real.log (b / a) := (Real.log_div hb.ne' ha.ne').symm
  have hup := Real.log_le_sub_one_of_pos hq
  have hlo := Real.one_sub_inv_le_log_of_pos hq
  rw [inv_div] at hlo
  rw [hlog]
  have e1 : (b - a) / b = 1 - a / b := by field_simp
  have e2 : 1 / a - 1 / b = (b - a) / (a * b) := by field_simp
  have e3 : b / a - 1 - (1 - a / b) = (b - a) * ((b - a) / (a * b)) := by field_simp
  have hnn : 0 ≤ (b - a) / (a * b) := div_nonneg (by linarith) (by positivity)
  have e4 : (b - a) * ((b - a) / (a * b)) ≤ (b - a) / (a * b) := by
    have : b - a ≤ 1 := by linarith
    nlinarith
  rw [abs_le, e2, e1]
  constructor <;> nlinarith

/-- Partial sums used in the proof of Mertens' second theorem. -/
noncomputable def mertensG (N : ℕ) : ℝ :=
  (∑ p ∈ Nat.primesLE N, (1 : ℝ) / p) - Real.log (Real.log N) -
    ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N

theorem mertensG_step (N : ℕ) (hN : 2 ≤ N) :
    |mertensG (N + 1) - mertensG N| ≤
      (mertens1Const + 1) * (1 / Real.log N - 1 / Real.log ((N + 1 : ℕ) : ℝ)) := by
  set a := Real.log N with ha_def
  set b := Real.log ((N + 1 : ℕ) : ℝ) with hb_def
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have ha : 0 < a := Real.log_pos (by linarith)
  have hab : a ≤ b := Real.log_le_log (by linarith) (by push_cast; linarith)
  have hb : 0 < b := by linarith
  have hb1 : b ≤ a + 1 := by
    have h1 : b - a = Real.log (((N + 1 : ℕ) : ℝ) / N) :=
      (Real.log_div (by positivity) (by positivity)).symm
    have h2 := Real.log_le_sub_one_of_pos (x := ((N + 1 : ℕ) : ℝ) / N) (by positivity)
    have h3 : ((N + 1 : ℕ) : ℝ) / N - 1 ≤ 1 := by
      push_cast
      rw [div_sub_one (by linarith), div_le_iff₀ (by linarith)]
      linarith
    linarith
  set S0 := ∑ p ∈ Nat.primesLE N, Real.log p / p
  set S1 := ∑ p ∈ Nat.primesLE (N + 1), Real.log p / p
  set F0 := ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p
  set F1 := ∑ p ∈ Nat.primesLE (N + 1), (1 : ℝ) / p
  have hstep : F1 - F0 = (S1 - S0) / b := recip_step N
  have hR : |S0 - a| ≤ mertens1Const := abs_sum_log_div_sub_log_le_nat N
  have hdiff : mertensG (N + 1) - mertensG N =
      (S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a)) := by
    have e : mertensG (N + 1) - mertensG N =
        (F1 - F0) - (Real.log b - Real.log a) - (S1 - b) / b + (S0 - a) / a := by
      simp only [mertensG]
      ring
    rw [e, hstep]
    field_simp
    ring
  have hE := abs_log_sub_log_sub_le ha hab hb1
  have hpos : 0 ≤ 1 / a - 1 / b := by
    rw [sub_nonneg]; exact one_div_le_one_div_of_le ha hab
  rw [hdiff]
  calc |(S0 - a) * (1 / a - 1 / b) + ((b - a) / b - (Real.log b - Real.log a))|
      ≤ |(S0 - a) * (1 / a - 1 / b)| + |(b - a) / b - (Real.log b - Real.log a)| := abs_add_le _ _
    _ ≤ mertens1Const * (1 / a - 1 / b) + (1 / a - 1 / b) := by
      rw [abs_mul, abs_of_nonneg hpos]
      gcongr
    _ = (mertens1Const + 1) * (1 / a - 1 / b) := by ring

theorem abs_mertensG_sub_le (N : ℕ) (hN : 2 ≤ N) :
    |mertensG N - mertensG 2| ≤ (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) := by
  induction N, hN using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have hs := mertensG_step n hn
    calc |mertensG (n + 1) - mertensG 2|
        = |(mertensG (n + 1) - mertensG n) + (mertensG n - mertensG 2)| := by ring_nf
      _ ≤ |mertensG (n + 1) - mertensG n| + |mertensG n - mertensG 2| := abs_add_le _ _
      _ ≤ _ := add_le_add hs ih
      _ = _ := by push_cast; ring


/-- The constant in Mertens' second theorem over the naturals. -/
noncomputable def mertens2NatConst : ℝ :=
  |mertensG 2| + (2 * mertens1Const + 1) / Real.log 2

theorem mertens1Const_nonneg : 0 ≤ mertens1Const := by
  have := primePowerConst_nonneg
  have h4 : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
  unfold mertens1Const; linarith

/-- **Mertens' second theorem** over the naturals: for `N ≥ 2`,
`|∑_{p ≤ N} 1 / p - log log N| ≤ mertens2NatConst`. -/
theorem abs_sum_inv_sub_log_log_le_nat (N : ℕ) (hN : 2 ≤ N) :
    |∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N)| ≤ mertens2NatConst := by
  have hN2 : (2 : ℝ) ≤ N := by exact_mod_cast hN
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN : Real.log 2 ≤ Real.log N := Real.log_le_log (by norm_num) hN2
  have hlN0 : 0 < Real.log N := by linarith
  have hG := abs_mertensG_sub_le N hN
  have hR := abs_sum_log_div_sub_log_le_nat N
  have hC := mertens1Const_nonneg
  have e : ∑ p ∈ Nat.primesLE N, (1 : ℝ) / p - Real.log (Real.log N) =
      mertensG 2 + (mertensG N - mertensG 2) +
        ((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N := by
    rw [show mertensG 2 + (mertensG N - mertensG 2) = mertensG N by ring]
    unfold mertensG; ring
  rw [e]
  have h1 : |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| ≤
      mertens1Const / Real.log 2 := by
    rw [abs_div, abs_of_pos hlN0]
    calc _ ≤ mertens1Const / Real.log N := div_le_div_of_nonneg_right hR hlN0.le
      _ ≤ mertens1Const / Real.log 2 := div_le_div_of_nonneg_left hC hl2 hlN
  have h2 : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
      (mertens1Const + 1) / Real.log 2 := by
    have : 0 ≤ 1 / Real.log N := by positivity
    have : (mertens1Const + 1) * (1 / Real.log 2 - 1 / Real.log N) ≤
        (mertens1Const + 1) * (1 / Real.log 2) := by
      apply mul_le_mul_of_nonneg_left _ (by linarith); linarith
    rw [div_eq_mul_one_div (mertens1Const + 1)]
    exact this
  have h3 : mertens2NatConst =
      |mertensG 2| + (mertens1Const + 1) / Real.log 2 + mertens1Const / Real.log 2 := by
    unfold mertens2NatConst; ring
  rw [h3]
  calc _ ≤ |mertensG 2 + (mertensG N - mertensG 2)| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := abs_add_le _ _
    _ ≤ |mertensG 2| + |mertensG N - mertensG 2| +
        |((∑ p ∈ Nat.primesLE N, Real.log p / p) - Real.log N) / Real.log N| := by
      gcongr; exact abs_add_le _ _
    _ ≤ _ := by linarith

theorem log_log_floor_le (x : ℝ) (hx : 2 ≤ x) :
    Real.log (Real.log ⌊x⌋₊) ≤ Real.log (Real.log x) ∧
      Real.log (Real.log x) ≤ Real.log (Real.log ⌊x⌋₊) + 1 := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hN2r : (2 : ℝ) ≤ ⌊x⌋₊ := by exact_mod_cast hN2
  have hlN : Real.log 2 ≤ Real.log ⌊x⌋₊ := Real.log_le_log (by norm_num) hN2r
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hlN0 : 0 < Real.log ⌊x⌋₊ := by linarith
  obtain ⟨h1, h2⟩ := log_le_log_floor_add x (by linarith)
  have hlx : 0 < Real.log x := by linarith
  constructor
  · exact Real.log_le_log hlN0 h1
  · have hq := Real.log_le_sub_one_of_pos (div_pos hlx hlN0)
    rw [Real.log_div hlx.ne' hlN0.ne'] at hq
    have : Real.log x / Real.log ⌊x⌋₊ - 1 ≤ 1 := by
      rw [div_sub_one hlN0.ne', div_le_iff₀ hlN0]; linarith
    linarith

/-- The constant in Mertens' second theorem over the reals. -/
noncomputable def mertens2Const : ℝ := mertens2NatConst + 1

/-- **Mertens' second theorem.** For real `x ≥ 2`,
`|∑_{p ≤ x} 1 / p - log log x| ≤ mertens2Const`. -/
theorem abs_sum_inv_sub_log_log_le (x : ℝ) (hx : 2 ≤ x) :
    |∑ p ∈ Nat.primesLE ⌊x⌋₊, (1 : ℝ) / p - Real.log (Real.log x)| ≤ mertens2Const := by
  have hN2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have h := abs_sum_inv_sub_log_log_le_nat ⌊x⌋₊ hN2
  obtain ⟨h1, h2⟩ := log_log_floor_le x hx
  unfold mertens2Const
  rw [abs_le] at h ⊢
  constructor <;> linarith [h.1, h.2]

theorem log_one_sub_inv_bounds {p : ℕ} (hp : p.Prime) :
    -(1 / (p : ℝ)) - Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 ≤
        Real.log (1 - 1 / (p : ℝ)) ∧
      Real.log (1 - 1 / (p : ℝ)) ≤ -(1 / (p : ℝ)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have hpos : 0 < 1 - 1 / (p : ℝ) := by
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  constructor
  · have h := Real.one_sub_inv_le_log_of_pos hpos
    have e : 1 - (1 - 1 / (p : ℝ))⁻¹ = -(1 / (p : ℝ)) - 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      have : (p : ℝ) - 1 ≠ 0 := by linarith
      have : (p : ℝ) ≠ 0 := by linarith
      field_simp
      ring
    rw [e] at h
    have hden : 0 < (p : ℝ) * ((p : ℝ) - 1) := by nlinarith
    have hlp : Real.log 2 ≤ Real.log p := Real.log_le_log (by norm_num) hp2
    have : 1 / ((p : ℝ) * ((p : ℝ) - 1)) ≤
        Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 := by
      rw [div_div, div_le_div_iff₀ hden (by positivity)]
      nlinarith
    linarith
  · have h := Real.log_le_sub_one_of_pos hpos
    linarith

/-- **Mertens' third theorem**, explicit form. For real `z ≥ 2`,
`exp (-c) / log z ≤ ∏_{p ≤ z} (1 - 1 / p) ≤ exp (mertens2Const) / log z`
with `c = mertens2Const + primePowerConst / log 2`. -/
theorem prod_one_sub_inv_bounds (z : ℝ) (hz : 2 ≤ z) :
    Real.exp (-(mertens2Const + primePowerConst / Real.log 2)) / Real.log z ≤
        ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ∧
      ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≤ Real.exp mertens2Const / Real.log z := by
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hne : ∀ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) ≠ 0 := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    intro h; linarith
  have hPpos : 0 < ∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ)) := by
    apply Finset.prod_pos
    intro p hp
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.mem_primesLE.mp hp).2.two_le
    have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hp2
    linarith
  have hlogP := Real.log_prod (s := Nat.primesLE ⌊z⌋₊) (f := fun p => (1 - 1 / (p : ℝ))) hne
  have hup : Real.log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) ≤
      -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p := by
    rw [hlogP, ← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun p hp => (log_one_sub_inv_bounds (Nat.mem_primesLE.mp hp).2).2
  have hlo : -∑ p ∈ Nat.primesLE ⌊z⌋₊, (1 : ℝ) / p - primePowerConst / Real.log 2 ≤
      Real.log (∏ p ∈ Nat.primesLE ⌊z⌋₊, (1 - 1 / (p : ℝ))) := by
    rw [hlogP]
    have hK := sum_log_div_mul_sub_one_le (Nat.primesLE ⌊z⌋₊)
    have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have hK' : ∑ p ∈ Nat.primesLE ⌊z⌋₊, Real.log p / ((p : ℝ) * ((p : ℝ) - 1)) / Real.log 2 ≤
        primePowerConst / Real.log 2 := by
      rw [← Finset.sum_div]; exact div_le_div_of_nonneg_right hK hl2.le
    have hs := Finset.sum_le_sum (s := Nat.primesLE ⌊z⌋₊) fun p hp =>
      (log_one_sub_inv_bounds (Nat.mem_primesLE.mp hp).2).1
    rw [Finset.sum_sub_distrib, Finset.sum_neg_distrib] at hs
    linarith
  have hM := abs_sum_inv_sub_log_log_le z hz
  rw [abs_le] at hM
  have hexp : ∀ t : ℝ, Real.exp t / Real.log z = Real.exp (t - Real.log (Real.log z)) := by
    intro t
    rw [Real.exp_sub, Real.exp_log hlz]
  rw [hexp, hexp, ← Real.exp_log hPpos]
  constructor
  · apply Real.exp_le_exp.mpr; linarith [hM.1, hM.2]
  · apply Real.exp_le_exp.mpr; linarith [hM.1, hM.2]

end OMALib.Mertens


open scoped Classical
open Finset

namespace OMALib.Sieve

variable {ι : Type*} [DecidableEq ι]

/-- The Selberg function `h(p) = g(p)/(1 - g(p))` attached to a local density `g`. -/
noncomputable def hFun (g : ι → ℝ) (p : ι) : ℝ := g p / (1 - g p)

/-- Selberg's normaliser `G = Σ_{S ∈ D} Π_{p ∈ S} h(p)` for a support family `D`. -/
noncomputable def selbergG (g : ι → ℝ) (D : Finset (Finset ι)) : ℝ :=
  ∑ S ∈ D, ∏ p ∈ S, hFun g p

/-- The optimal Selberg weights
`λ_S = (-1)^{|S|} (Π_{p∈S} g(p)⁻¹) G⁻¹ Σ_{T ∈ D, S ⊆ T} Π_{p∈T} h(p)`. -/
noncomputable def selbergWeight (g : ι → ℝ) (D : Finset (Finset ι)) (S : Finset ι) : ℝ :=
  (-1) ^ S.card * (∏ p ∈ S, (g p)⁻¹) / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p

/-- Inclusion-exclusion over an interval `[U, T]` of the subset lattice. -/
theorem sum_interval_neg_one_pow {U T : Finset ι} (hUT : U ⊆ T) :
    ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card = if T = U then (-1) ^ U.card else 0 := by
  have h1 : ∑ S ∈ T.powerset with U ⊆ S, ((-1 : ℝ)) ^ S.card
      = ∑ V ∈ (T \ U).powerset, (-1 : ℝ) ^ U.card * (-1) ^ V.card := by
    refine Finset.sum_nbij' (fun S => S \ U) (fun V => U ∪ V) ?_ ?_ ?_ ?_ ?_
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS ⊢
      exact sdiff_subset_sdiff hS.1 le_rfl
    · intro V hV
      simp only [mem_filter, mem_powerset] at hV ⊢
      refine ⟨union_subset hUT (hV.trans sdiff_subset), subset_union_left⟩
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      exact union_sdiff_of_subset hS.2
    · intro V hV
      simp only [mem_powerset] at hV
      have : Disjoint U V := by
        rw [disjoint_iff_ne]; intro a ha b hb hab; subst hab
        have := hV hb; simp at this; exact this.2 ha
      exact union_sdiff_cancel_left this
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      rw [← pow_add, add_comm, card_sdiff_add_card_eq_card hS.2]
  have h2 : ∑ V ∈ (T \ U).powerset, ((-1 : ℝ)) ^ V.card = if T \ U = ∅ then 1 else 0 := by
    have := congrArg (Int.cast : ℤ → ℝ) (sum_powerset_neg_one_pow_card (x := T \ U))
    push_cast at this
    rw [this]
  rw [h1, ← mul_sum, h2]
  have : T \ U = ∅ ↔ T = U := by
    constructor
    · intro h; exact Subset.antisymm (sdiff_eq_empty_iff_subset.mp h) hUT
    · intro h; subst h; simp
  by_cases hT : T = U
  · simp [hT]
  · rw [if_neg (by rwa [this]), if_neg hT, mul_zero]

section Abstract

variable {Q : Finset ι} {g : ι → ℝ} {D : Finset (Finset ι)}

omit [DecidableEq ι] in
theorem hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {p : ι} (hp : p ∈ Q) :
    0 < hFun g p := div_pos (hg0 p hp) (by linarith [hg1 p hp])

omit [DecidableEq ι] in
theorem prod_hFun_pos (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S : Finset ι}
    (hS : S ⊆ Q) : 0 < ∏ p ∈ S, hFun g p :=
  prod_pos fun _ hp => hFun_pos hg0 hg1 (hS hp)

omit [DecidableEq ι] in
/-- `G ≥ 1`, since the empty set contributes `1`. -/
theorem one_le_selbergG (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : 1 ≤ selbergG g D := by
  unfold selbergG
  have := single_le_sum (f := fun S => ∏ p ∈ S, hFun g p)
    (fun S hS => (prod_hFun_pos hg0 hg1 (hDQ S hS)).le) hemp
  simpa using this

theorem selbergWeight_mul_prod (hg0 : ∀ p ∈ Q, 0 < g p) {S : Finset ι} (hS : S ⊆ Q) :
    selbergWeight g D S * ∏ p ∈ S, g p
      = (-1) ^ S.card / selbergG g D * ∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p := by
  unfold selbergWeight
  have h : (∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p = 1 := by
    rw [← prod_mul_distrib]
    exact prod_eq_one fun p hp => inv_mul_cancel₀ (hg0 p (hS hp)).ne'
  calc _ = (-1) ^ S.card / selbergG g D * (∑ T ∈ D with S ⊆ T, ∏ p ∈ T, hFun g p) *
        ((∏ p ∈ S, (g p)⁻¹) * ∏ p ∈ S, g p) := by ring
    _ = _ := by rw [h, mul_one]

/-- The diagonalising variables `y_U = Σ_{S ∈ D, U ⊆ S} λ_S g(S)` of the Selberg weights. -/
theorem selbergY (hg0 : ∀ p ∈ Q, 0 < g p) (hDQ : ∀ S ∈ D, S ⊆ Q)
    (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (U : Finset ι) :
    ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / selbergG g D else 0 := by
  set G := selbergG g D
  set hS : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have e1 : ∑ S ∈ D with U ⊆ S, selbergWeight g D S * ∏ p ∈ S, g p
      = ∑ S ∈ D, ∑ T ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0 := by
    rw [sum_filter]
    refine sum_congr rfl fun S hSD => ?_
    by_cases hU : U ⊆ S
    · rw [if_pos hU, selbergWeight_mul_prod hg0 (hDQ S hSD), mul_sum, sum_filter]
      refine sum_congr rfl fun T _ => ?_
      by_cases hST : S ⊆ T <;> simp [hU, hST, hS, G]
    · rw [if_neg hU]; symm
      exact sum_eq_zero fun T _ => by simp [hU]
  rw [e1, sum_comm]
  have e2 : ∀ T ∈ D, (∑ S ∈ D, if U ⊆ S ∧ S ⊆ T then (-1) ^ S.card / G * hS T else 0)
      = if T = U then (-1) ^ U.card / G * hS U else 0 := by
    intro T hT
    rw [← sum_filter]
    by_cases hUT : U ⊆ T
    · have hf : D.filter (fun S => U ⊆ S ∧ S ⊆ T) = T.powerset.filter (fun S => U ⊆ S) := by
        ext S; simp only [mem_filter, mem_powerset]
        constructor
        · rintro ⟨_, h1, h2⟩; exact ⟨h2, h1⟩
        · rintro ⟨h2, h1⟩; exact ⟨hdown T hT S h2, h1, h2⟩
      rw [hf, ← sum_mul, ← sum_div, sum_interval_neg_one_pow hUT]
      by_cases hTU : T = U
      · subst hTU; simp
      · simp [hTU]
    · have hTU : T ≠ U := by rintro rfl; exact hUT le_rfl
      rw [if_neg hTU]
      refine sum_eq_zero fun S hS' => ?_
      simp only [mem_filter] at hS'
      exact absurd (hS'.2.1.trans hS'.2.2) hUT
  rw [sum_congr rfl e2, sum_ite_eq']
  split_ifs <;> ring

theorem prod_union_eq (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1) {S₁ S₂ : Finset ι}
    (h₁ : S₁ ⊆ Q) (_h₂ : S₂ ⊆ Q) :
    ∏ p ∈ S₁ ∪ S₂, g p = (∏ p ∈ S₁, g p) * (∏ p ∈ S₂, g p) *
      ∑ U ∈ Q.powerset, if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0 := by
  have hinv : (∏ p ∈ S₁ ∩ S₂, g p)⁻¹ = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← prod_inv_distrib]
    have : ∀ p ∈ S₁ ∩ S₂, (g p)⁻¹ = 1 + (hFun g p)⁻¹ := by
      intro p hp
      have hp' : p ∈ Q := h₁ (mem_inter.mp hp).1
      have a := hg0 p hp'; have b := hg1 p hp'
      unfold hFun; rw [inv_div]; field_simp; ring
    rw [prod_congr rfl this, prod_one_add]
    exact sum_congr rfl fun U _ => by rw [prod_inv_distrib]
  have hsum : ∑ U ∈ Q.powerset, (if U ⊆ S₁ ∧ U ⊆ S₂ then (∏ p ∈ U, hFun g p)⁻¹ else 0)
      = ∑ U ∈ (S₁ ∩ S₂).powerset, (∏ p ∈ U, hFun g p)⁻¹ := by
    rw [← sum_filter]
    congr 1
    ext U; simp only [mem_filter, mem_powerset, subset_inter_iff]
    constructor
    · exact fun h => h.2
    · exact fun h => ⟨h.1.trans h₁, h⟩
  have hne : (∏ p ∈ S₁ ∩ S₂, g p) ≠ 0 :=
    (prod_pos fun p hp => hg0 p (h₁ (mem_inter.mp hp).1)).ne'
  rw [hsum, ← hinv, ← prod_union_inter (s₁ := S₁) (s₂ := S₂)]
  field_simp

/-- The Selberg quadratic form evaluated at the optimal weights equals `1 / G`. -/
theorem selberg_mainTerm (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D) :
    ∑ S₁ ∈ D, ∑ S₂ ∈ D, selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
      = 1 / selbergG g D := by
  set G := selbergG g D with hG
  set a : Finset ι → ℝ := fun S => selbergWeight g D S * ∏ p ∈ S, g p
  set w : Finset ι → ℝ := fun U => (∏ p ∈ U, hFun g p)⁻¹
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have e1 : ∀ S₁ ∈ D, ∀ S₂ ∈ D,
      selbergWeight g D S₁ * selbergWeight g D S₂ * ∏ p ∈ S₁ ∪ S₂, g p
        = ∑ U ∈ Q.powerset, w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0)) := by
    intro S₁ h₁ S₂ h₂
    rw [prod_union_eq hg0 hg1 (hDQ _ h₁) (hDQ _ h₂), mul_sum, mul_sum]
    refine sum_congr rfl fun U _ => ?_
    by_cases u1 : U ⊆ S₁ <;> by_cases u2 : U ⊆ S₂ <;> simp [u1, u2, a, w]
    ring
  rw [sum_congr rfl fun S₁ h₁ => sum_congr rfl fun S₂ h₂ => e1 S₁ h₁ S₂ h₂]
  have eswap : ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∑ U ∈ Q.powerset,
      w U * ((if U ⊆ S₁ then a S₁ else 0) * (if U ⊆ S₂ then a S₂ else 0))
      = ∑ U ∈ Q.powerset, w U * ((∑ S ∈ D with U ⊆ S, a S) * (∑ S ∈ D with U ⊆ S, a S)) := by
    simp_rw [sum_filter, sum_mul_sum, mul_sum]
    conv_lhs => arg 2; ext S₁; rw [sum_comm]
    rw [sum_comm]
  rw [eswap]
  have hy : ∀ U, ∑ S ∈ D with U ⊆ S, a S
      = if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0 :=
    selbergY hg0 hDQ hdown
  simp_rw [hy]
  have e3 : ∀ U ∈ Q.powerset, w U * ((if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0) *
      (if U ∈ D then (-1) ^ U.card * (∏ p ∈ U, hFun g p) / G else 0))
      = if U ∈ D then (∏ p ∈ U, hFun g p) / G ^ 2 else 0 := by
    intro U hU
    split_ifs with hUD
    · have hpos := prod_hFun_pos hg0 hg1 (hDQ U hUD)
      simp only [w]
      field_simp
      rw [← pow_mul, mul_comm (U.card) 2, pow_mul]; simp
    · simp
  rw [sum_congr rfl e3, ← sum_filter]
  have : Q.powerset.filter (fun U => U ∈ D) = D := by
    ext U; simp only [mem_filter, mem_powerset]
    exact ⟨fun h => h.2, fun h => ⟨hDQ U h, h⟩⟩
  rw [this, ← sum_div]
  change G / G ^ 2 = 1 / G
  field_simp

/-- The optimal Selberg weights satisfy `|λ_S| ≤ 1`. -/
theorem abs_selbergWeight_le (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    {S : Finset ι} (hS : S ∈ D) : |selbergWeight g D S| ≤ 1 := by
  set G := selbergG g D with hG
  set hp : Finset ι → ℝ := fun T => ∏ p ∈ T, hFun g p
  have hG1 : 1 ≤ G := one_le_selbergG hg0 hg1 hDQ hemp
  have hSQ := hDQ S hS
  have hnn : ∀ T ⊆ Q, 0 ≤ hp T := fun T hT => (prod_hFun_pos hg0 hg1 hT).le
  have hginv : 0 < ∏ p ∈ S, (g p)⁻¹ := prod_pos fun p h => inv_pos.mpr (hg0 p (hSQ h))
  have habs : |selbergWeight g D S|
      = (∏ p ∈ S, (g p)⁻¹) * (∑ T ∈ D with S ⊆ T, hp T) / G := by
    unfold selbergWeight
    rw [abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_pos hginv, abs_of_pos (by linarith : (0:ℝ) < G),
      abs_of_nonneg (sum_nonneg fun T hT => hnn T (hDQ T (mem_filter.mp hT).1))]
    ring
  rw [habs, div_le_one (by linarith)]
  have key : ∀ T ∈ D.filter (fun T => S ⊆ T),
      (∏ p ∈ S, (g p)⁻¹) * hp T = ∑ W ∈ S.powerset, hp (W ∪ (T \ S)) := by
    intro T hT
    have hST := (mem_filter.mp hT).2
    have h1 : hp T = hp S * hp (T \ S) := by
      simp only [hp]; rw [mul_comm, prod_sdiff hST]
    have h2 : (∏ p ∈ S, (g p)⁻¹) * hp S = ∏ p ∈ S, (1 + hFun g p) := by
      simp only [hp]; rw [← prod_mul_distrib]
      refine prod_congr rfl fun p h => ?_
      have a := hg0 p (hSQ h); have b := hg1 p (hSQ h)
      have c : 1 - g p ≠ 0 := by linarith
      unfold hFun; field_simp; ring
    rw [h1, ← mul_assoc, h2, prod_one_add, sum_mul]
    refine sum_congr rfl fun W hW => ?_
    simp only [hp]
    rw [prod_union]
    exact disjoint_of_subset_left (mem_powerset.mp hW) disjoint_sdiff
  rw [mul_sum, sum_congr rfl key, sum_comm, ← sum_product']
  rw [← sum_image (s := S.powerset ×ˢ D.filter (fun T => S ⊆ T)) (g := fun x => x.1 ∪ (x.2 \ S))
    (f := hp)]
  · apply sum_le_sum_of_subset_of_nonneg
    · intro U hU
      simp only [mem_image, mem_product, mem_powerset, mem_filter] at hU
      obtain ⟨⟨W, T⟩, ⟨hW, hT, _⟩, rfl⟩ := hU
      exact hdown T hT _ (union_subset (hW.trans (by assumption)) sdiff_subset)
    · intro U hU _
      exact hnn U (hDQ U hU)
  · intro x hx y hy hxy
    simp only [coe_product, Set.mem_prod, mem_coe, mem_powerset, mem_filter] at hx hy
    simp only at hxy
    have e1 : x.1 = (x.1 ∪ (x.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hx.1]
    have e2 : y.1 = (y.1 ∪ (y.2 \ S)) ∩ S := by
      rw [union_inter_distrib_right, sdiff_inter_self, union_empty, inter_eq_left.mpr hy.1]
    have f1 : x.2 = S ∪ (x.1 ∪ (x.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hx.1, union_sdiff_of_subset hx.2.2]
    have f2 : y.2 = S ∪ (y.1 ∪ (y.2 \ S)) := by
      rw [← union_assoc, union_eq_left.mpr hy.1, union_sdiff_of_subset hy.2.2]
    exact Prod.ext (by rw [e1, e2, hxy]) (by rw [f1, f2, hxy])

theorem selbergWeight_empty (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hemp : ∅ ∈ D) : selbergWeight g D ∅ = 1 := by
  have hG1 : 1 ≤ selbergG g D := one_le_selbergG hg0 hg1 hDQ hemp
  unfold selbergWeight
  simp only [card_empty, pow_zero, prod_empty, one_mul, empty_subset, filter_true_of_mem,
    implies_true]
  change 1 / selbergG g D * selbergG g D = 1
  field_simp

/-- **Selberg's upper-bound sieve, abstract form.**

`A` is a finite family of objects, `E a` is the set of primes dividing `a`, `Q` is the finite
set of sieving primes, and `D` is any down-closed family of subsets of `Q` containing `∅` (the
support of the Selberg weights; for the classical sieve, the sets of primes with product `< z`).
If for every `S ⊆ Q` the number of `a` divisible by all of `S` is `X * Π_{p∈S} g p + r S`, with
`0 < g p < 1`, then the number of `a` free of all primes of `Q` is at most
`X / G + Σ_{S₁, S₂ ∈ D} |r (S₁ ∪ S₂)|`, where `G = selbergG g D`. -/
theorem selberg_sieve_abstract {α : Type*} (A : Finset α) (E : α → Finset ι)
    (hg0 : ∀ p ∈ Q, 0 < g p) (hg1 : ∀ p ∈ Q, g p < 1)
    (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D) (hemp : ∅ ∈ D)
    (X : ℝ) (r : Finset ι → ℝ)
    (hr : ∀ S ⊆ Q, ((A.filter (fun a => S ⊆ E a)).card : ℝ) = X * ∏ p ∈ S, g p + r S) :
    ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
  set lam := selbergWeight g D
  have step1 : ((A.filter (fun a => Disjoint Q (E a))).card : ℝ)
      ≤ ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2 := by
    rw [card_filter]; push_cast
    refine sum_le_sum fun a _ => ?_
    split_ifs with hd
    · have : (∑ S ∈ D, if S ⊆ E a then lam S else 0) = lam ∅ := by
        have e := sum_ite_eq' D ∅ lam
        rw [if_pos hemp] at e
        rw [← e]
        refine sum_congr rfl fun S hS => ?_
        by_cases hS0 : S = ∅
        · subst hS0; simp
        · have : ¬ S ⊆ E a := by
            intro h
            apply hS0
            exact subset_empty.mp fun x hx =>
              (disjoint_left.mp hd (hDQ S hS hx) (h hx)).elim
          simp [this, hS0]
      have e1 : lam ∅ = 1 := selbergWeight_empty hg0 hg1 hDQ hemp
      rw [this, e1]; norm_num
    · positivity
  have step2 : ∑ a ∈ A, (∑ S ∈ D, if S ⊆ E a then lam S else 0) ^ 2
      = ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ) := by
    simp_rw [sq, sum_mul_sum, card_filter]
    push_cast
    rw [sum_comm]
    refine sum_congr rfl fun S₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun S₂ _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun a _ => ?_
    by_cases h1 : S₁ ⊆ E a <;> by_cases h2 : S₂ ⊆ E a <;> simp [h1, h2, union_subset_iff]
  have step3 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ *
          ((A.filter (fun a => S₁ ∪ S₂ ⊆ E a)).card : ℝ)
      = X * (∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * ∏ p ∈ S₁ ∪ S₂, g p)
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂) := by
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₁ h₁ => ?_
    rw [mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun S₂ h₂ => ?_
    rw [hr _ (union_subset (hDQ _ h₁) (hDQ _ h₂))]; ring
  have step4 : ∑ S₁ ∈ D, ∑ S₂ ∈ D, lam S₁ * lam S₂ * r (S₁ ∪ S₂)
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have a1 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₁
    have a2 := abs_selbergWeight_le hg0 hg1 hDQ hdown hemp h₂
    calc lam S₁ * lam S₂ * r (S₁ ∪ S₂) ≤ |lam S₁ * lam S₂ * r (S₁ ∪ S₂)| := le_abs_self _
      _ = |lam S₁| * |lam S₂| * |r (S₁ ∪ S₂)| := by rw [abs_mul, abs_mul]
      _ ≤ 1 * 1 * |r (S₁ ∪ S₂)| := by gcongr
      _ = _ := by ring
  rw [selberg_mainTerm hg0 hg1 hDQ hdown hemp] at step3
  calc _ ≤ _ := step1
    _ = _ := step2
    _ = _ := step3
    _ ≤ X / selbergG g D + ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)| := by
      rw [mul_one_div]; linarith

end Abstract

-- Counting residue conditions


theorem count_periodic_mul (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hper : ∀ n, P n ↔ P (n % m)) (q : ℕ) :
    Nat.count P (m * q) = q * Nat.count P m := by
  induction q with
  | zero => simp
  | succ q ih =>
    have hfun : (fun k => P (m * q + k)) = P := by
      funext k; apply propext
      rw [hper (m * q + k), hper k, Nat.mul_add_mod]
    rw [Nat.mul_succ, Nat.count_add, ih]
    have : Nat.count (fun k => P (m * q + k)) m = Nat.count P m := by
      simp_rw [hfun]
    rw [this]; ring

/-- Counting a periodic set in an initial segment: if `P` is `m`-periodic with `K` solutions
in `[0, m)`, then the number of solutions in `[0, N)` is `N K / m` up to an error of at most `K`. -/
theorem card_filter_range_periodic (P : ℕ → Prop) [DecidablePred P] {m : ℕ} (hm : 0 < m)
    (hper : ∀ n, P n ↔ P (n % m)) (N : ℕ) :
    |(((range N).filter P).card : ℝ) - N * ((range m).filter P).card / m|
      ≤ ((range m).filter P).card := by
  rw [← Nat.count_eq_card_filter_range, ← Nat.count_eq_card_filter_range]
  set K := Nat.count P m
  have hN : N = m * (N / m) + N % m := (Nat.div_add_mod N m).symm
  have hc : Nat.count P N = (N / m) * K + Nat.count P (N % m) := by
    conv_lhs => rw [hN]
    rw [Nat.count_add, count_periodic_mul P hper]
    congr 1
    congr 1
    funext k; apply propext
    rw [hper (m * (N / m) + k), hper k, Nat.mul_add_mod]
  have hle : Nat.count P (N % m) ≤ K := Nat.count_monotone P (Nat.mod_lt N hm).le
  have hmR : (0 : ℝ) < m := by exact_mod_cast hm
  have hsR : ((N % m : ℕ) : ℝ) < m := by exact_mod_cast Nat.mod_lt N hm
  have hNR : (N : ℝ) = m * ((N / m : ℕ) : ℝ) + ((N % m : ℕ) : ℝ) := by exact_mod_cast hN
  rw [hc, abs_le]
  push_cast
  have hleR : ((Nat.count P (N % m) : ℕ) : ℝ) ≤ K := by exact_mod_cast hle
  have hK0 : (0 : ℝ) ≤ K := by positivity
  have e : (N : ℝ) * K / m = ((N / m : ℕ) : ℝ) * K + ((N % m : ℕ) : ℝ) * K / m := by
    rw [hNR]; field_simp
  have h2 : ((N % m : ℕ) : ℝ) * K / m ≤ K := by
    rw [div_le_iff₀ hmR]; nlinarith
  have h3 : 0 ≤ ((N % m : ℕ) : ℝ) * K / m := by positivity
  rw [e]
  constructor <;> nlinarith [Nat.cast_nonneg (α := ℝ) (Nat.count P (N % m))]


theorem card_filter_range_mul (F : ℕ → Prop) [DecidablePred F] {p : ℕ} (hp : 0 < p) (m : ℕ) :
    ((range (p * m)).filter F).card
      = ∑ j ∈ range p, ((range m).filter (fun t => F (j + p * t))).card := by
  have : ((range (p * m)).filter F).card
      = ((range p ×ˢ range m).filter (fun x => F (x.1 + p * x.2))).card := by
    refine Finset.card_nbij' (fun r => (r % p, r / p)) (fun x => x.1 + p * x.2) ?_ ?_ ?_ ?_
    · intro r hr
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hr ⊢
      refine ⟨⟨Nat.mod_lt _ hp, ?_⟩, by rw [Nat.mod_add_div]; exact hr.2⟩
      exact Nat.div_lt_of_lt_mul hr.1
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx ⊢
      refine ⟨?_, hx.2⟩
      calc x.1 + p * x.2 < p + p * x.2 := by omega
        _ = p * (x.2 + 1) := by ring
        _ ≤ p * m := Nat.mul_le_mul_left _ hx.1.2
    · intro r _
      simp only [Nat.mod_add_div]
    · intro x hx
      simp only [coe_filter, mem_range, Set.mem_ofPred_eq, mem_product] at hx
      simp only
      refine Prod.ext ?_ ?_
      · simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hx.1.1]
      · simp only [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt hx.1.1, zero_add]
  rw [this, card_filter, sum_product]
  refine sum_congr rfl fun j _ => ?_
  rw [card_filter]

theorem card_filter_range_shift (P : ℕ → Prop) [DecidablePred P] {m p : ℕ} (hm : 0 < m) (hpm : Nat.Coprime p m)
    (hper : ∀ n, P n ↔ P (n % m)) (j : ℕ) :
    ((range m).filter (fun t => P (j + p * t))).card = ((range m).filter P).card := by
  set f : ℕ → ℕ := fun t => (j + p * t) % m
  have hinj : Set.InjOn f (range m) := by
    intro t ht t' ht' h
    simp only [coe_range, Set.mem_Iio] at ht ht'
    have h1 : j + p * t ≡ j + p * t' [MOD m] := h
    have h2 := Nat.ModEq.add_left_cancel' j h1
    have h3 := Nat.ModEq.cancel_left_of_coprime (by rw [Nat.gcd_comm]; exact hpm) h2
    have := Nat.mod_eq_of_lt ht; have := Nat.mod_eq_of_lt ht'
    unfold Nat.ModEq at h3; omega
  have himg : (range m).image f = range m := by
    apply eq_of_subset_of_card_le
    · intro u hu
      simp only [mem_image, mem_range] at hu ⊢
      obtain ⟨t, _, rfl⟩ := hu
      exact Nat.mod_lt _ hm
    · rw [card_image_of_injOn hinj]
  have hfilt : (range m).filter (fun t => P (j + p * t)) = (range m).filter (fun t => P (f t)) := by
    refine filter_congr fun t _ => ?_
    simp only [f]; exact hper _
  have himg2 : (range m).filter P = ((range m).filter (fun t => P (f t))).image f := by
    ext u
    simp only [mem_filter, mem_image]
    constructor
    · rintro ⟨hu, hP⟩
      rw [← himg] at hu
      obtain ⟨t, ht, rfl⟩ := mem_image.mp hu
      exact ⟨t, ⟨ht, hP⟩, rfl⟩
    · rintro ⟨t, ⟨ht, hP⟩, rfl⟩
      exact ⟨mem_range.mpr (Nat.mod_lt _ hm), hP⟩
  rw [hfilt, himg2, card_image_of_injOn (hinj.mono (filter_subset _ _))]

/-- Chinese remainder count: if each condition `C p` is `p`-periodic, the number of residues
modulo `Π_{p∈S} p` satisfying all of them is `Π_{p∈S} ω(p)`. -/
theorem card_filter_range_prod (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    ((range (∏ p ∈ S, p)).filter (fun r => ∀ p ∈ S, C p r)).card
      = ∏ p ∈ S, ((range p).filter (C p)).card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hpS ih =>
    have hp := hS p (mem_insert_self p S)
    have hS' : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
    have hm : 0 < ∏ q ∈ S, q := prod_pos fun q hq => (hS' q hq).pos
    have hcop : Nat.Coprime p (∏ q ∈ S, q) := Nat.Coprime.prod_right fun q hq =>
      (Nat.coprime_primes hp (hS' q hq)).mpr (fun h => hpS (h ▸ hq))
    rw [prod_insert hpS, prod_insert hpS, card_filter_range_mul (fun r => ∀ q ∈ insert p S, C q r) hp.pos, ← ih hS']
    have hperS : ∀ n, (∀ q ∈ S, C q n) ↔ (∀ q ∈ S, C q (n % ∏ q ∈ S, q)) := by
      intro n
      refine forall₂_congr fun q hq => ?_
      have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
      rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
    have step : ∀ j ∈ range p,
        ((range (∏ q ∈ S, q)).filter (fun t => ∀ q ∈ insert p S, C q (j + p * t))).card
          = if C p j then ((range (∏ q ∈ S, q)).filter (fun r => ∀ q ∈ S, C q r)).card else 0 := by
      intro j hj
      have hj' : ∀ t, C p (j + p * t) ↔ C p j := by
        intro t
        rw [hper p, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (mem_range.mp hj)]
      simp_rw [forall_mem_insert, hj']
      split_ifs with hc
      · simp only [hc, true_and]
        convert card_filter_range_shift (fun n => ∀ q ∈ S, C q n) hm hcop hperS j using 2
      · simp [hc]
    rw [sum_congr rfl step, ← sum_filter, sum_const, smul_eq_mul]

-- Selberg's sieve for residue conditions

/-- The number `ω(p)` of residues `r ∈ [0, p)` that are removed by the local condition `C p`. -/
noncomputable def omega (C : ℕ → ℕ → Prop) (p : ℕ) : ℕ := ((range p).filter (C p)).card

/-- The classical Selberg support: sets of primes from `Q` whose product is `< z`. -/
noncomputable def levelFamily (Q : Finset ℕ) (z : ℕ) : Finset (Finset ℕ) :=
  Q.powerset.filter (fun S => ∏ p ∈ S, p < z)

/-- The number of `n < N` meeting every condition `C p`, `p ∈ S`, is `N Π_{p∈S} ω(p)/p` up to an
error of at most `Π_{p∈S} ω(p)`. -/
theorem card_residue_error (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (N : ℕ) :
    |(((range N).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
        - N * ∏ p ∈ S, ((omega C p : ℝ) / p)| ≤ ∏ p ∈ S, (omega C p : ℝ) := by
  have hm : 0 < ∏ p ∈ S, p := prod_pos fun p hp => (hS p hp).pos
  have hper' : ∀ n, (∀ p ∈ S, C p n) ↔ (∀ p ∈ S, C p (n % ∏ q ∈ S, q)) := by
    intro n
    refine forall₂_congr fun q hq => ?_
    have := Nat.mod_mod_of_dvd n (dvd_prod_of_mem (fun i : ℕ => i) hq)
    rw [hper q (n % ∏ q ∈ S, q), this, ← hper q n]
  have hcount := card_filter_range_periodic (fun n => ∀ p ∈ S, C p n) hm hper' N
  have hK := card_filter_range_prod C hper S hS
  have hK' : (((range (∏ p ∈ S, p)).filter (fun n => ∀ p ∈ S, C p n)).card : ℝ)
      = ∏ p ∈ S, (omega C p : ℝ) := by
    have e : ∏ i ∈ S, omega C i = ∏ p ∈ S, ((range p).filter (C p)).card := rfl
    rw [← Nat.cast_prod, e, ← hK]
  rw [hK'] at hcount
  convert hcount using 3
  rw [prod_div_distrib]; push_cast; ring

/-- **Selberg's sieve for residue conditions.** For each prime `p ∈ Q` let `C p` be a
`p`-periodic condition on `ℕ` holding for `ω(p)` residues, with `0 < ω(p) < p`. Then the number
of `n < N` satisfying no condition `C p`, `p ∈ Q`, is at most
`N / G + Σ_{S₁,S₂ ∈ D} Π_{p ∈ S₁ ∪ S₂} ω(p)`, with `G = selbergG (ω/p) D`, for any down-closed
support family `D ∋ ∅` of subsets of `Q`. -/
theorem selberg_residue (N : ℕ) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p)
    (D : Finset (Finset ℕ)) (hDQ : ∀ S ∈ D, S ⊆ Q) (hdown : ∀ S ∈ D, ∀ T ⊆ S, T ∈ D)
    (hemp : ∅ ∈ D) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) D
        + ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
  set g : ℕ → ℝ := fun p => (omega C p : ℝ) / p
  have hg0 : ∀ p ∈ Q, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast hω0 p hp) (by exact_mod_cast (hQ p hp).pos)
  have hg1 : ∀ p ∈ Q, g p < 1 := fun p hp => by
    have : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
    simp only [g]; rw [div_lt_one this]; exact_mod_cast hω1 p hp
  set E : ℕ → Finset ℕ := fun n => Q.filter (fun p => C p n)
  set r : Finset ℕ → ℝ := fun S =>
    (((range N).filter (fun n => S ⊆ E n)).card : ℝ) - N * ∏ p ∈ S, g p
  have key := selberg_sieve_abstract (range N) E hg0 hg1 hDQ hdown hemp (N : ℝ) r
    (fun S _ => by simp only [r]; rw [add_sub_cancel])
  have hrem : ∑ S₁ ∈ D, ∑ S₂ ∈ D, |r (S₁ ∪ S₂)|
      ≤ ∑ S₁ ∈ D, ∑ S₂ ∈ D, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) := by
    refine sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => ?_
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset (hDQ _ h₁) (hDQ _ h₂)
    have hc : ((range N).filter (fun n => S₁ ∪ S₂ ⊆ E n)).card
        = ((range N).filter (fun n => ∀ p ∈ S₁ ∪ S₂, C p n)).card := by
      congr 1; ext n
      simp only [E, mem_filter, subset_iff]
      exact ⟨fun h => ⟨h.1, fun p hp => (h.2 hp).2⟩, fun h => ⟨h.1, fun p hp => ⟨hSQ hp, h.2 p hp⟩⟩⟩
    have := card_residue_error C hper (S₁ ∪ S₂) (fun p hp => hQ p (hSQ hp)) N
    simp only [r]; rw [hc]
    exact this
  have k2 := key.trans (add_le_add le_rfl hrem)
  have hc : ((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card
      = ((range N).filter (fun n => Disjoint Q (E n))).card := by
    congr 1; ext n
    simp only [E, disjoint_left, mem_filter, not_and]
    exact ⟨fun h => ⟨h.1, fun p hp _ => h.2 p hp⟩, fun h => ⟨h.1, fun p hp => h.2 hp hp⟩⟩
  have hc' : (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      = (((range N).filter (fun n => Disjoint Q (E n))).card : ℝ) := by
    exact_mod_cast hc
  rw [hc']
  exact k2

theorem levelFamily_subset {Q : Finset ℕ} {z : ℕ} : ∀ S ∈ levelFamily Q z, S ⊆ Q :=
  fun _ hS => mem_powerset.mp (mem_filter.mp hS).1

theorem levelFamily_down {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) {z : ℕ} :
    ∀ S ∈ levelFamily Q z, ∀ T ⊆ S, T ∈ levelFamily Q z := by
  intro S hS T hT
  simp only [levelFamily, mem_filter, mem_powerset] at hS ⊢
  refine ⟨hT.trans hS.1, lt_of_le_of_lt ?_ hS.2⟩
  exact prod_le_prod_of_subset_of_one_le' hT fun p hp _ => (hQ p (hS.1 hp)).one_lt.le

theorem empty_mem_levelFamily {Q : Finset ℕ} {z : ℕ} (hz : 2 ≤ z) : ∅ ∈ levelFamily Q z := by
  simp only [levelFamily, mem_filter, empty_mem_powerset, prod_empty, true_and]; omega

theorem card_levelFamily_le {Q : Finset ℕ} (hQ : ∀ p ∈ Q, p.Prime) (z : ℕ) :
    (levelFamily Q z).card ≤ z := by
  have := card_le_card_of_injOn (s := levelFamily Q z) (t := range z) (fun S => ∏ p ∈ S, p)
    (fun S hS => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS
      simp only [coe_range, Set.mem_Iio]; exact hS.2)
    (fun S hS T hT h => by
      simp only [levelFamily, coe_filter, mem_powerset, Set.mem_ofPred_eq] at hS hT
      have h1 := Nat.primeFactors_prod (s := S) fun p hp => hQ p (hS.1 hp)
      have h2 := Nat.primeFactors_prod (s := T) fun p hp => hQ p (hT.1 hp)
      simp only at h
      rw [← h1, ← h2, h])
  simpa using this

/-- **Selberg's sieve at level `z`, with a crude explicit remainder.** With the classical support
`levelFamily Q z` (products of primes `< z`), the number of `n < N` meeting no condition `C p`,
`p ∈ Q`, is at most `N / G + z ^ 4`. -/
theorem selberg_residue_level (N z : ℕ) (hz : 2 ≤ z) (Q : Finset ℕ) (hQ : ∀ p ∈ Q, p.Prime)
    (C : ℕ → ℕ → Prop) (hper : ∀ p n, C p n ↔ C p (n % p))
    (hω0 : ∀ p ∈ Q, 0 < omega C p) (hω1 : ∀ p ∈ Q, omega C p < p) :
    (((range N).filter (fun n => ∀ p ∈ Q, ¬ C p n)).card : ℝ)
      ≤ N / selbergG (fun p => (omega C p : ℝ) / p) (levelFamily Q z) + (z : ℝ) ^ 4 := by
  have key := selberg_residue N Q hQ C hper hω0 hω1 (levelFamily Q z) levelFamily_subset
    (levelFamily_down hQ) (empty_mem_levelFamily hz)
  refine key.trans (add_le_add le_rfl ?_)
  have hterm : ∀ S₁ ∈ levelFamily Q z, ∀ S₂ ∈ levelFamily Q z,
      ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ (z : ℝ) ^ 2 := by
    intro S₁ h₁ S₂ h₂
    have h₁' := h₁; have h₂' := h₂
    simp only [levelFamily, mem_filter, mem_powerset] at h₁' h₂'
    have hSQ : S₁ ∪ S₂ ⊆ Q := union_subset h₁'.1 h₂'.1
    have a : ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ) ≤ ∏ p ∈ S₁ ∪ S₂, (p : ℝ) :=
      prod_le_prod (fun p _ => by positivity)
        (fun p hp => by exact_mod_cast (hω1 p (hSQ hp)).le)
    have b : ∏ p ∈ S₁ ∪ S₂, p ≤ (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p := by
      rw [← prod_union_inter]
      exact Nat.le_mul_of_pos_right _ (prod_pos fun p hp => (hQ p (h₁'.1 (mem_inter.mp hp).1)).pos)
    have c : (∏ p ∈ S₁, p) * ∏ p ∈ S₂, p ≤ z * z :=
      Nat.mul_le_mul h₁'.2.le h₂'.2.le
    have : ((∏ p ∈ S₁ ∪ S₂, p : ℕ) : ℝ) ≤ (z : ℝ) ^ 2 := by
      rw [sq]; exact_mod_cast b.trans c
    push_cast at this
    linarith
  calc ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, ∏ p ∈ S₁ ∪ S₂, (omega C p : ℝ)
      ≤ ∑ S₁ ∈ levelFamily Q z, ∑ S₂ ∈ levelFamily Q z, (z : ℝ) ^ 2 :=
        sum_le_sum fun S₁ h₁ => sum_le_sum fun S₂ h₂ => hterm S₁ h₁ S₂ h₂
    _ = ((levelFamily Q z).card : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        simp only [sum_const, nsmul_eq_mul]; ring
    _ ≤ (z : ℝ) ^ 2 * (z : ℝ) ^ 2 := by
        have h1 : ((levelFamily Q z).card : ℝ) ≤ z := by exact_mod_cast card_levelFamily_le hQ z
        have h0 : (0 : ℝ) ≤ ((levelFamily Q z).card : ℝ) := Nat.cast_nonneg _
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ h0 h1 2) (by positivity)
    _ = (z : ℝ) ^ 4 := by ring

/-- `selbergG` only depends on `g` on the primes of `Q`. -/
theorem selbergG_congr {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h : ∀ p ∈ Q, g p = g' p) : selbergG g D = selbergG g' D := by
  unfold selbergG hFun
  exact sum_congr rfl fun S hS => prod_congr rfl fun p hp => by rw [h p (hDQ S hS hp)]



-- A lower bound for G (Rankin's trick)

/-- **Rankin lower bound for Selberg's `G`.** If `Q ⊆ Qbig` consists of primes and `h ≥ 0`
on `Qbig`, then for every `ε ≥ 0`,
`Π_{p∈Q} (1 + h p) - z^{-ε} Π_{p∈Q} (1 + h p · p^ε) ≤ G` (support `levelFamily Qbig z`). -/
theorem selbergG_ge_rankin (g : ℕ → ℝ) (Q Qbig : Finset ℕ) (hQQ : Q ⊆ Qbig)
    (_hQ : ∀ p ∈ Q, p.Prime) (hh : ∀ p ∈ Qbig, 0 ≤ hFun g p) (z : ℕ) (hz : 1 ≤ z)
    {ε : ℝ} (hε : 0 ≤ ε) :
    ∏ p ∈ Q, (1 + hFun g p) - (z : ℝ) ^ (-ε) * ∏ p ∈ Q, (1 + hFun g p * (p : ℝ) ^ ε)
      ≤ selbergG g (levelFamily Qbig z) := by
  have hzR : (1 : ℝ) ≤ z := by exact_mod_cast hz
  have hz0 : (0 : ℝ) < z := by linarith
  have hnn : ∀ S ∈ Q.powerset, 0 ≤ ∏ p ∈ S, hFun g p := fun S hS =>
    prod_nonneg fun p hp => hh p (hQQ (mem_powerset.mp hS hp))
  rw [prod_one_add, prod_one_add]
  rw [← sum_filter_add_sum_filter_not Q.powerset (fun S => ∏ p ∈ S, p < z)]
  have h1 : ∑ S ∈ Q.powerset with ∏ p ∈ S, p < z, ∏ p ∈ S, hFun g p
      ≤ selbergG g (levelFamily Qbig z) := by
    unfold selbergG
    apply sum_le_sum_of_subset_of_nonneg
    · intro S hS
      simp only [mem_filter, mem_powerset] at hS
      simp only [levelFamily, mem_filter, mem_powerset]
      exact ⟨hS.1.trans hQQ, hS.2⟩
    · intro S hS _
      simp only [levelFamily, mem_filter, mem_powerset] at hS
      exact prod_nonneg fun p hp => hh p (hS.1 hp)
  have h2 : ∑ S ∈ Q.powerset with ¬ ∏ p ∈ S, p < z, ∏ p ∈ S, hFun g p
      ≤ (z : ℝ) ^ (-ε) * ∑ S ∈ Q.powerset, ∏ p ∈ S, hFun g p * (p : ℝ) ^ ε := by
    rw [mul_sum]
    refine (sum_le_sum_of_subset_of_nonneg (filter_subset (fun S : Finset ℕ => ¬ ∏ p ∈ S, p < z) Q.powerset) ?_).trans' ?_
    · intro S hS _
      have := hnn S hS
      rw [prod_mul_distrib]
      exact mul_nonneg (Real.rpow_nonneg hz0.le _)
        (mul_nonneg this (prod_nonneg fun p _ => Real.rpow_nonneg (Nat.cast_nonneg p) _))
    · refine sum_le_sum fun S hS => ?_
      simp only [mem_filter, not_lt] at hS
      have hpos := hnn S hS.1
      rw [prod_mul_distrib, Real.finsetProd_rpow _ _ (fun p _ => Nat.cast_nonneg p)]
      have hge : (z : ℝ) ^ ε ≤ (∏ p ∈ S, (p : ℝ)) ^ ε := by
        apply Real.rpow_le_rpow hz0.le _ hε
        have := hS.2
        rw [← Nat.cast_prod]; exact_mod_cast this
      have hzz : (z : ℝ) ^ (-ε) * (z : ℝ) ^ ε = 1 := by
        rw [Real.rpow_neg hz0.le, inv_mul_cancel₀ (Real.rpow_pos_of_pos hz0 ε).ne']
      have : 1 ≤ (z : ℝ) ^ (-ε) * (∏ p ∈ S, (p : ℝ)) ^ ε := by
        rw [← hzz]
        exact mul_le_mul_of_nonneg_left hge (Real.rpow_nonneg hz0.le _)
      nlinarith
  linarith

-- Prime triples with general offsets (0, a, a + c)

/-- The local condition of the general-offset prime-triple sieve: `p ∣ n (n + a) (n + a + c)`. -/
def genCond (a c p n : ℕ) : Prop := p ∣ n * (n + a) * (n + a + c)

theorem genCond_periodic (a c p n : ℕ) : genCond a c p n ↔ genCond a c p (n % p) := by
  unfold genCond
  simp only [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod, Nat.add_mod, Nat.mod_mod]

/-- The singular modulus of the offsets `(0, a, a + c)`: `6 * a * c * (a + c)`
(always divisible by `6`). -/
def genMod (a c : ℕ) : ℕ := 6 * a * c * (a + c)

theorem six_dvd_genMod (a c : ℕ) : 6 ∣ genMod a c := ⟨a * c * (a + c), by unfold genMod; ring⟩

theorem two_dvd_genMod (a c : ℕ) : 2 ∣ genMod a c :=
  dvd_trans (by decide : 2 ∣ 6) (six_dvd_genMod a c)

theorem three_dvd_genMod (a c : ℕ) : 3 ∣ genMod a c :=
  dvd_trans (by decide : 3 ∣ 6) (six_dvd_genMod a c)

theorem genMod_pos (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) : 0 < genMod a c := by
  have ha' : 0 < a := by omega
  have hc' : 0 < c := by omega
  unfold genMod
  positivity

theorem dvd_genMod_of_dvd_a {a c q : ℕ} (h : q ∣ a) : q ∣ genMod a c := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨6 * k * c * (q * k + c), by unfold genMod; ring⟩

theorem dvd_genMod_of_dvd_c {a c q : ℕ} (h : q ∣ c) : q ∣ genMod a c := by
  obtain ⟨k, rfl⟩ := h
  exact ⟨6 * a * k * (a + q * k), by unfold genMod; ring⟩

theorem dvd_genMod_of_dvd_ac {a c q : ℕ} (h : q ∣ a + c) : q ∣ genMod a c := by
  obtain ⟨k, hk⟩ := h
  exact ⟨6 * a * c * k, by unfold genMod; rw [hk]; ring⟩

/-- The Selberg local density surrogate: `1` on the primes dividing `6 a c (a + c)`
(the true count there is `1` or `2`), and `3` elsewhere (the true count is `3`). -/
def genOmega (a c p : ℕ) : ℕ := if p ∣ genMod a c then 1 else 3

theorem genOmega_pos (a c p : ℕ) : 0 < genOmega a c p := by
  unfold genOmega; split_ifs <;> norm_num

theorem genOmega_lt (a c p : ℕ) (hp : p.Prime) : genOmega a c p < p := by
  unfold genOmega
  split_ifs with h
  · exact hp.one_lt
  · have h2 : p ≠ 2 := fun h' => h (h' ▸ two_dvd_genMod a c)
    have h3 : p ≠ 3 := fun h' => h (h' ▸ three_dvd_genMod a c)
    have h4 : p ≠ 4 := fun h' => by subst h'; norm_num at hp
    have := hp.two_le
    omega

/-- The primes `> 3` below `z`: the sieve support.  (The primes `2` and `3` are excluded because
the local count `ω(p)` can equal `p` there, which the Selberg normalisation forbids; dropping
them only weakens the upper bound.) -/
noncomputable def genQ (z : ℕ) : Finset ℕ := (Nat.primesBelow z).filter (fun p => 3 < p)

/-- Selberg's `G(z)` for the general-offset prime-triple sieve. -/
noncomputable def genG (a c z : ℕ) : ℝ :=
  selbergG (fun p => (genOmega a c p : ℝ) / p) (levelFamily (genQ z) z)

theorem dvd_add_iff_of_lt {p r a : ℕ} (hp : 0 < p) (hr : r < p) :
    p ∣ r + a ↔ r = (p - a % p) % p := by
  have ham : a % p < p := Nat.mod_lt a hp
  rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod, Nat.mod_eq_of_lt hr]
  by_cases h0 : a % p = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, add_zero, Nat.mod_eq_of_lt hr]
  · rw [Nat.mod_eq_of_lt (by omega : p - a % p < p)]
    constructor
    · intro h
      have hlt : r + a % p < 2 * p := by omega
      have hpos : 0 < r + a % p := by omega
      obtain ⟨k, hk⟩ := Nat.dvd_of_mod_eq_zero h
      have hk1 : k = 1 := by nlinarith
      rw [hk1, mul_one] at hk
      omega
    · intro h
      rw [h, show p - a % p + a % p = p by omega, Nat.mod_self]

theorem genCond_iff_of_lt {a c p r : ℕ} (hp : p.Prime) (hr : r < p) :
    genCond a c p r ↔ r = 0 ∨ r = (p - a % p) % p ∨ r = (p - (a + c) % p) % p := by
  unfold genCond
  rw [hp.dvd_mul, hp.dvd_mul, Nat.dvd_iff_mod_eq_zero, Nat.mod_eq_of_lt hr]
  have h1 := dvd_add_iff_of_lt (a := a) hp.pos hr
  have h2 := dvd_add_iff_of_lt (a := a + c) hp.pos hr
  rw [h1, show r + a + c = r + (a + c) by ring, h2, or_assoc]

/-- The local condition has at most three roots modulo a prime. -/
theorem omega_genCond_le_three (a c p : ℕ) (hp : p.Prime) :
    omega (genCond a c) p ≤ 3 := by
  unfold omega
  have hsub : (range p).filter (genCond a c p)
      ⊆ ({0, (p - a % p) % p, (p - (a + c) % p) % p} : Finset ℕ) := by
    intro r hr
    simp only [mem_filter, mem_range] at hr
    have := (genCond_iff_of_lt hp hr.1).mp hr.2
    simpa only [mem_insert, mem_singleton] using this
  refine le_trans (card_le_card hsub) ?_
  refine le_trans (card_insert_le (0 : ℕ) _) ?_
  have h2 : ({(p - a % p) % p, (p - (a + c) % p) % p} : Finset ℕ).card ≤ 2 := by
    simpa using card_insert_le ((p - a % p) % p) ({(p - (a + c) % p) % p} : Finset ℕ)
  omega

/-- `0` is always a root, so the local count is at least one. -/
theorem one_le_omega_genCond (a c p : ℕ) (hp : p.Prime) : 1 ≤ omega (genCond a c) p := by
  unfold omega
  have h0 : 0 ∈ (range p).filter (genCond a c p) := by
    simp only [mem_filter, mem_range]
    exact ⟨hp.pos, by unfold genCond; simp⟩
  exact card_pos.mpr ⟨0, h0⟩

/-- Off the singular primes (`p ∤ 6 a c (a + c)`) the local condition has exactly three roots. -/
theorem omega_genCond_of_not_dvd {a c p : ℕ} (hp : p.Prime) (hpd : ¬ p ∣ genMod a c) :
    omega (genCond a c) p = 3 := by
  unfold omega
  have ha : ¬ p ∣ a := fun h => hpd (dvd_genMod_of_dvd_a h)
  have hc : ¬ p ∣ c := fun h => hpd (dvd_genMod_of_dvd_c h)
  have hac : ¬ p ∣ a + c := fun h => hpd (dvd_genMod_of_dvd_ac h)
  have ham0 : a % p ≠ 0 := fun h => ha (Nat.dvd_of_mod_eq_zero h)
  have hacm0 : (a + c) % p ≠ 0 := fun h => hac (Nat.dvd_of_mod_eq_zero h)
  have ham_lt : a % p < p := Nat.mod_lt a hp.pos
  have hacm_lt : (a + c) % p < p := Nat.mod_lt (a + c) hp.pos
  have hne_mod : a % p ≠ (a + c) % p := by
    intro h
    have h1 : a + 0 ≡ a + c [MOD p] := by
      rw [Nat.add_zero]; exact h
    have h2 : 0 ≡ c [MOD p] := Nat.ModEq.add_left_cancel' a h1
    have h3 : c % p = 0 := by rw [Nat.ModEq, Nat.zero_mod] at h2; exact h2.symm
    exact hc (Nat.dvd_of_mod_eq_zero h3)
  set r1 := p - a % p
  set r2 := p - (a + c) % p
  have hr1_lt : r1 < p := by omega
  have hr2_lt : r2 < p := by omega
  have hr1_pos : 0 < r1 := by omega
  have hr2_pos : 0 < r2 := by omega
  have hr12 : r1 ≠ r2 := by omega
  have hf : (range p).filter (genCond a c p) = {0, r1, r2} := by
    ext r
    simp only [mem_filter, mem_range, mem_insert, mem_singleton]
    constructor
    · rintro ⟨hr, hc⟩
      rw [genCond_iff_of_lt hp hr,
        Nat.mod_eq_of_lt hr1_lt, Nat.mod_eq_of_lt hr2_lt] at hc
      exact hc
    · rintro (rfl | rfl | rfl)
      · exact ⟨hp.pos, by unfold genCond; simp⟩
      · exact ⟨hr1_lt, (genCond_iff_of_lt hp hr1_lt).mpr
          (Or.inr (Or.inl (Nat.mod_eq_of_lt hr1_lt).symm))⟩
      · exact ⟨hr2_lt, (genCond_iff_of_lt hp hr2_lt).mpr
          (Or.inr (Or.inr (Nat.mod_eq_of_lt hr2_lt).symm))⟩
  rw [hf, card_insert_of_notMem, card_insert_of_notMem, card_singleton]
  · simp only [mem_singleton]; exact hr12
  · simp only [mem_insert, mem_singleton]; omega

theorem genOmega_le_omega (a c p : ℕ) (hp : p.Prime) :
    genOmega a c p ≤ omega (genCond a c) p := by
  unfold genOmega
  split_ifs with h
  · exact one_le_omega_genCond a c p hp
  · rw [omega_genCond_of_not_dvd hp h]

/-- Monotonicity of Selberg's `G` in the local density. -/
theorem selbergG_mono {Q : Finset ℕ} {D : Finset (Finset ℕ)} (hDQ : ∀ S ∈ D, S ⊆ Q)
    {g g' : ℕ → ℝ} (h0 : ∀ p ∈ Q, 0 ≤ g p) (h : ∀ p ∈ Q, g p ≤ g' p)
    (h1 : ∀ p ∈ Q, g' p < 1) :
    selbergG g D ≤ selbergG g' D := by
  unfold selbergG
  refine sum_le_sum fun S hS => ?_
  refine prod_le_prod (fun p hp => ?_) fun p hp => ?_
  · have hg1 : g p < 1 := lt_of_le_of_lt (h p (hDQ S hS hp)) (h1 p (hDQ S hS hp))
    unfold hFun
    exact div_nonneg (h0 p (hDQ S hS hp)) (by linarith)
  · have hg0 : 0 ≤ g p := h0 p (hDQ S hS hp)
    have hle : g p ≤ g' p := h p (hDQ S hS hp)
    have hlt : g' p < 1 := h1 p (hDQ S hS hp)
    unfold hFun
    rw [div_le_div_iff₀ (by linarith) (by linarith)]
    nlinarith

/-- Selberg upper bound for general-offset prime triples `p, p + a, p + a + c` at level `z`. -/
theorem card_gen_triples_le_sieve (a c x z : ℕ) (hz : 2 ≤ z) :
    (((range (x + 1)).filter (fun p => p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime)).card : ℝ)
      ≤ z + (x + 1) / genG a c z + (z : ℝ) ^ 4 := by
  have hQ : ∀ p ∈ genQ z, p.Prime :=
    fun p hp => (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2
  have hsub : (range (x + 1)).filter (fun p => p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime)
      ⊆ range z ∪ (range (x + 1)).filter (fun n => ∀ p ∈ genQ z, ¬ genCond a c p n) := by
    intro n hn
    simp only [mem_filter, mem_range] at hn
    simp only [mem_union, mem_range, mem_filter]
    by_cases hnz : n < z
    · exact Or.inl hnz
    · right
      obtain ⟨hnx, h0, h1, h2⟩ := hn
      refine ⟨hnx, fun q hq hdiv => ?_⟩
      have hq' := Nat.mem_primesBelow.mp (mem_filter.mp hq).1
      unfold genCond at hdiv
      rcases (hq'.2.dvd_mul).mp hdiv with h | h
      · rcases (hq'.2.dvd_mul).mp h with h | h
        · have := (Nat.prime_dvd_prime_iff_eq hq'.2 h0).mp h; omega
        · have := (Nat.prime_dvd_prime_iff_eq hq'.2 h1).mp h; omega
      · have := (Nat.prime_dvd_prime_iff_eq hq'.2 h2).mp h; omega
  have hω0 : ∀ p ∈ genQ z, 0 < omega (genCond a c) p :=
    fun p hp => one_le_omega_genCond a c p (hQ p hp)
  have hω1 : ∀ p ∈ genQ z, omega (genCond a c) p < p := fun p hp => by
    have hle : omega (genCond a c) p ≤ 3 := omega_genCond_le_three a c p (hQ p hp)
    have := (mem_filter.mp hp).2
    omega
  have hsieve := selberg_residue_level (x + 1) z hz (genQ z) hQ (genCond a c)
    (genCond_periodic a c) hω0 hω1
  push_cast at hsieve
  have hm0 : ∀ p ∈ genQ z, 0 ≤ (fun p => (genOmega a c p : ℝ) / p) p := fun p hp =>
    div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hmle : ∀ p ∈ genQ z,
      (fun p => (genOmega a c p : ℝ) / p) p ≤ (fun p => (omega (genCond a c) p : ℝ) / p) p :=
    fun p hp => by
      have := genOmega_le_omega a c p (hQ p hp)
      have hp0 : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
      exact div_le_div_of_nonneg_right (by exact_mod_cast this) hp0.le
  have hmlt : ∀ p ∈ genQ z, (fun p => (omega (genCond a c) p : ℝ) / p) p < 1 := fun p hp => by
    have hp0 : (0 : ℝ) < p := by exact_mod_cast (hQ p hp).pos
    rw [div_lt_one hp0]
    exact_mod_cast hω1 p hp
  have hmono : genG a c z ≤
      selbergG (fun p => (omega (genCond a c) p : ℝ) / p) (levelFamily (genQ z) z) :=
    selbergG_mono levelFamily_subset hm0 hmle hmlt
  have hGpos : 0 < genG a c z := by
    have h1 := one_le_selbergG (Q := genQ z)
      (g := fun p => (genOmega a c p : ℝ) / p) (D := levelFamily (genQ z) z)
      (fun p hp => div_pos (by exact_mod_cast genOmega_pos a c p)
        (by exact_mod_cast (hQ p hp).pos))
      (fun p hp => by
        rw [div_lt_one (by exact_mod_cast (hQ p hp).pos)]
        exact_mod_cast genOmega_lt a c p (hQ p hp))
      levelFamily_subset (empty_mem_levelFamily hz)
    unfold genG; linarith
  have hdiv : ((x : ℝ) + 1) / selbergG (fun p => (omega (genCond a c) p : ℝ) / p)
        (levelFamily (genQ z) z) ≤ ((x : ℝ) + 1) / genG a c z :=
    div_le_div_of_nonneg_left (by positivity) hGpos hmono
  have hcard := card_le_card hsub
  have hu := card_union_le (range z)
    ((range (x + 1)).filter (fun n => ∀ p ∈ genQ z, ¬ genCond a c p n))
  rw [card_range] at hu
  have h1 : (((range (x + 1)).filter
      (fun p => p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime)).card : ℝ)
      ≤ z + (((range (x + 1)).filter
        (fun n => ∀ p ∈ genQ z, ¬ genCond a c p n)).card : ℝ) := by
    exact_mod_cast hcard.trans hu
  linarith [hsieve, hdiv, h1]
/-- Choice of sieve level `z = ⌊x^(1/8)⌋₊` for the three-dimensional sieve. -/
theorem exists_level_triple (x : ℕ) (hx : 65536 ≤ x) :
    ∃ z : ℕ, 2 ≤ z ∧ ((z : ℝ) + (z : ℝ) ^ 4) * Real.log x ^ 3 ≤ 256 * x ∧
      Real.log x ≤ 16 * Real.log z := by
  set y : ℝ := (x : ℝ) ^ ((1 : ℝ) / 8) with hydef
  have hx0 : (0 : ℝ) ≤ x := Nat.cast_nonneg x
  have hy0 : 0 ≤ y := Real.rpow_nonneg hx0 _
  have hy8 : y ^ 8 = x := by
    rw [hydef, ← Real.rpow_natCast, ← Real.rpow_mul hx0]; norm_num
  have hxR : (65536 : ℝ) ≤ x := by exact_mod_cast hx
  have hy4 : 4 ≤ y := by
    by_contra h; push Not at h
    have : y ^ 8 < 4 ^ 8 := pow_lt_pow_left₀ h hy0 (by norm_num)
    rw [hy8] at this; norm_num at this; linarith
  set z := ⌊y⌋₊
  have hzle : (z : ℝ) ≤ y := Nat.floor_le hy0
  have hzgt : y < z + 1 := Nat.lt_floor_add_one y
  have hz3 : (3 : ℝ) < z := by linarith
  have hz2 : 2 ≤ z := by
    have : (2 : ℝ) < z := by linarith
    exact_mod_cast this.le
  have hzpos : (0 : ℝ) < z := by linarith
  have hlogx : Real.log x = 8 * Real.log y := by
    rw [← hy8, Real.log_pow]; norm_num
  have hlogy : Real.log y ≤ y := (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
  have hlogy0 : 0 ≤ Real.log y := Real.log_nonneg (by linarith)
  refine ⟨z, hz2, ?_, ?_⟩
  · have h1 : (z : ℝ) + (z : ℝ) ^ 4 ≤ 2 * y ^ 4 := by
      have : (z : ℝ) ^ 4 ≤ y ^ 4 := pow_le_pow_left₀ hzpos.le hzle 4
      have : y ≤ y ^ 4 := by
        nlinarith [pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) (by linarith : (1 : ℝ) ≤ y) 3]
      linarith
    have h2 : Real.log x ^ 3 ≤ 512 * y ^ 3 := by
      rw [hlogx, mul_pow]
      have h3 : Real.log y ^ 3 ≤ y ^ 3 := pow_le_pow_left₀ hlogy0 hlogy 3
      linarith
    have h4 : 0 ≤ Real.log x ^ 3 := pow_nonneg (by linarith) 3
    calc ((z : ℝ) + (z : ℝ) ^ 4) * Real.log x ^ 3
        ≤ (2 * y ^ 4) * (512 * y ^ 3) := mul_le_mul h1 h2 h4 (by positivity)
      _ = 256 * 4 * y ^ 7 := by ring
      _ ≤ 256 * y * y ^ 7 := by
          have hy7 : 0 ≤ y ^ 7 := pow_nonneg hy0 7
          nlinarith
      _ = 256 * y ^ 8 := by ring
      _ = 256 * x := by rw [hy8]
  · have hzy : y / 2 ≤ z := by linarith
    have h1 : Real.log (y / 2) ≤ Real.log z := Real.log_le_log (by linarith) hzy
    rw [Real.log_div (by linarith) (by norm_num)] at h1
    have h2 : Real.log 4 ≤ Real.log y := Real.log_le_log (by norm_num) hy4
    have h3 : Real.log 4 = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
    rw [hlogx]; linarith

/-- The singular-series factor `∏_{p ∣ 6 a c (a + c), p > 3} (1 + 3 / p)`. -/
noncomputable def genSingularProduct (a c : ℕ) : ℝ :=
  ∏ p ∈ (genMod a c).primeFactors with 3 < p, (1 + 3 / (p : ℝ))

theorem one_le_genSingularProduct (a c : ℕ) : 1 ≤ genSingularProduct a c := by
  unfold genSingularProduct
  have := prod_le_prod
    (s := (genMod a c).primeFactors.filter (fun p => 3 < p)) (f := fun _ : ℕ => (1 : ℝ))
    (g := fun p : ℕ => 1 + 3 / (p : ℝ)) (fun _ _ => zero_le_one)
    (fun p _ => by
      have : (0 : ℝ) ≤ 3 / (p : ℝ) := by positivity
      linarith)
  simpa using this

theorem prod_one_sub_sq_mul_ge_gen (a c : ℕ) (h0 : 0 < genMod a c) :
    1 / 9 ≤ (∏ p ∈ (genMod a c).primeFactors, (1 - 1 / (p : ℝ)) ^ 2)
      * genSingularProduct a c := by
  have h2d : 2 ∈ (genMod a c).primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_two, two_dvd_genMod a c, h0.ne'⟩
  have h3d : 3 ∈ (genMod a c).primeFactors := Nat.mem_primeFactors.mpr
    ⟨Nat.prime_three, three_dvd_genMod a c, h0.ne'⟩
  have h3er : 3 ∈ (genMod a c).primeFactors.erase 2 := mem_erase.mpr ⟨by norm_num, h3d⟩
  have hfilt : (genMod a c).primeFactors.filter (fun p => 3 < p)
      = ((genMod a c).primeFactors.erase 2).erase 3 := by
    ext p
    simp only [mem_filter, mem_erase]
    constructor
    · rintro ⟨hp, hgt⟩
      exact ⟨by omega, by omega, hp⟩
    · rintro ⟨h3, h2, hp⟩
      have hge := (Nat.prime_of_mem_primeFactors hp).two_le
      exact ⟨hp, by omega⟩
  have hsplit : ∏ p ∈ (genMod a c).primeFactors, (1 - 1 / (p : ℝ)) ^ 2
      = (1 / 9 : ℝ) * ∏ p ∈ (genMod a c).primeFactors with 3 < p, (1 - 1 / (p : ℝ)) ^ 2 := by
    rw [← mul_prod_erase (genMod a c).primeFactors (fun p => (1 - 1 / (p : ℝ)) ^ 2) h2d,
      ← mul_prod_erase ((genMod a c).primeFactors.erase 2)
        (fun p => (1 - 1 / (p : ℝ)) ^ 2) h3er, ← hfilt]
    norm_num
    ring
  rw [hsplit, mul_assoc]
  unfold genSingularProduct
  rw [← prod_mul_distrib]
  have hge1 : (1 : ℝ) ≤ ∏ p ∈ (genMod a c).primeFactors with 3 < p,
      ((1 - 1 / (p : ℝ)) ^ 2 * (1 + 3 / (p : ℝ))) := by
    have := prod_le_prod (s := (genMod a c).primeFactors.filter (fun p => 3 < p))
      (f := fun _ : ℕ => (1 : ℝ))
      (g := fun p : ℕ => (1 - 1 / (p : ℝ)) ^ 2 * (1 + 3 / (p : ℝ)))
      (fun _ _ => zero_le_one) fun p hp => by
        simp only [mem_filter] at hp
        have hpr := Nat.prime_of_mem_primeFactors hp.1
        have hpne4 : p ≠ 4 := fun h => by subst h; norm_num at hpr
        have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by omega)
        have hppos : (0 : ℝ) < p := by linarith
        have e : (1 - 1 / (p : ℝ)) ^ 2 * (1 + 3 / (p : ℝ)) - 1 =
            ((p : ℝ) * ((p : ℝ) - 5) + 3) / (p : ℝ) ^ 3 := by
          field_simp
          ring
        have hnum : (0 : ℝ) ≤ (p : ℝ) * ((p : ℝ) - 5) + 3 := by nlinarith
        have hdiv : (0 : ℝ) ≤ ((p : ℝ) * ((p : ℝ) - 5) + 3) / (p : ℝ) ^ 3 :=
          div_nonneg hnum (by positivity)
        linarith
    simpa using this
  linarith

theorem gen_hFun (a c : ℕ) {p : ℕ} (hp : p.Prime) :
    hFun (fun p => (genOmega a c p : ℝ) / p) p
      = (genOmega a c p : ℝ) / ((p : ℝ) - genOmega a c p) := by
  have hlt : (genOmega a c p : ℝ) < p := by exact_mod_cast genOmega_lt a c p hp
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  unfold hFun
  have : (p : ℝ) - genOmega a c p ≠ 0 := by linarith
  field_simp

theorem gen_hFun_nonneg (a c : ℕ) {p : ℕ} (hp : p.Prime) :
    0 ≤ hFun (fun p => (genOmega a c p : ℝ) / p) p := by
  rw [gen_hFun a c hp]
  have hlt : (genOmega a c p : ℝ) < p := by exact_mod_cast genOmega_lt a c p hp
  exact div_nonneg (Nat.cast_nonneg _) (by linarith)

theorem gen_hFun_le (a c : ℕ) {p : ℕ} (hp : p.Prime) :
    hFun (fun p => (genOmega a c p : ℝ) / p) p ≤ 8 / p := by
  rw [gen_hFun a c hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  unfold genOmega
  split_ifs with h
  · push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith
  · have h2 : p ≠ 2 := fun h' => h (h' ▸ two_dvd_genMod a c)
    have h3 : p ≠ 3 := fun h' => h (h' ▸ three_dvd_genMod a c)
    have h4 : p ≠ 4 := fun h' => by subst h'; norm_num at hp
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by have := hp.two_le; omega)
    push_cast
    rw [div_le_div_iff₀ (by linarith) (by linarith)]; linarith

theorem gen_one_add_hFun_ge (a c : ℕ) {p : ℕ} (hp : p.Prime) :
    (1 - 1 / (p : ℝ))⁻¹ ^ 3 * (if p ∣ genMod a c then (1 - 1 / (p : ℝ)) ^ 2 else 1)
      ≤ 1 + hFun (fun p => (genOmega a c p : ℝ) / p) p := by
  rw [gen_hFun a c hp]
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp.two_le
  have e : 1 - 1 / (p : ℝ) = ((p : ℝ) - 1) / p := by field_simp
  rw [e, inv_div]
  unfold genOmega
  split_ifs with h
  · push_cast
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    have hp0 : (0 : ℝ) < p := by linarith
    have heq : ((p : ℝ) / ((p : ℝ) - 1)) ^ 3 * (((p : ℝ) - 1) / p) ^ 2 =
        1 + 1 / ((p : ℝ) - 1) := by
      field_simp
      ring
    linarith
  · have h2 : p ≠ 2 := fun h' => h (h' ▸ two_dvd_genMod a c)
    have h3 : p ≠ 3 := fun h' => h (h' ▸ three_dvd_genMod a c)
    have h4 : p ≠ 4 := fun h' => by subst h'; norm_num at hp
    have hp5 : (5 : ℝ) ≤ p := by exact_mod_cast (show 5 ≤ p by have := hp.two_le; omega)
    push_cast
    rw [mul_one, div_pow, show (1 : ℝ) + 3 / ((p : ℝ) - 3) = p / ((p : ℝ) - 3) by
      have : (p : ℝ) - 3 ≠ 0 := by linarith
      field_simp; ring]
    have hp1 : (0 : ℝ) < (p : ℝ) - 1 := by linarith
    rw [div_le_div_iff₀ (by positivity) (by linarith)]
    nlinarith [sq_nonneg (p : ℝ)]
/-- Rankin step for the general-offset sieve: with `log Y ≤ log z / 49`,
`genG a c z ≥ ½ ∏_{p ≤ Y, p > 3} (1 + h(p))`. -/
theorem gen_rankin_half (a c z Y : ℕ) (hY3 : 3 ≤ Y) (hYz : Y < z)
    (hlYup : Real.log Y ≤ Real.log z / 49)
    (hM1 : ∀ N : ℕ, ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + Real.log 4) :
    (1 / 2) * ∏ p ∈ (Nat.primesLE Y).filter (fun p => 3 < p),
        (1 + hFun (fun p => (genOmega a c p : ℝ) / p) p)
      ≤ genG a c z := by
  set g : ℕ → ℝ := fun p => (genOmega a c p : ℝ) / p
  have hYR : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast (show 2 ≤ z by omega)
  set Q := (Nat.primesLE Y).filter (fun p => 3 < p)
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  have hQQ : Q ⊆ genQ z := fun p hp => by
    have h' := Nat.mem_primesLE.mp (mem_filter.mp hp).1
    exact mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega, h'.2⟩, (mem_filter.mp hp).2⟩
  set ε : ℝ := 1 / Real.log Y
  have hε : 0 ≤ ε := by positivity
  have hrank := selbergG_ge_rankin g Q (genQ z) hQQ hQp
    (fun p hp => gen_hFun_nonneg a c (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2)
    z (by omega) hε
  change _ ≤ genG a c z at hrank
  set H : ℕ → ℝ := fun p => hFun g p
  have hH0 : ∀ p ∈ Q, 0 ≤ H p := fun p hp => gen_hFun_nonneg a c (hQp p hp)
  have hpe : ∀ p ∈ Q, (p : ℝ) ^ ε - 1 ≤ 2 * (Real.log p / Real.log Y) := by
    intro p hp
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).one_lt.le
    have hlp : 0 ≤ Real.log p := Real.log_nonneg hp1
    have hlpY : Real.log p ≤ Real.log Y :=
      Real.log_le_log (by linarith) (by exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).1)
    have ht : |Real.log p * ε| ≤ 1 := by
      rw [abs_of_nonneg (by positivity)]
      simp only [ε]; rw [mul_one_div, div_le_one hlY]; exact hlpY
    rw [Real.rpow_def_of_pos (by linarith)]
    have := (abs_le.mp (Real.abs_exp_sub_one_le ht)).2
    rw [abs_of_nonneg (by positivity)] at this
    have e : Real.log p * ε = Real.log p / Real.log Y := by simp only [ε]; ring
    rw [← e]; exact this
  have hsumtail : ∑ p ∈ Q, H p * ((p : ℝ) ^ ε - 1) ≤ 48 := by
    calc ∑ p ∈ Q, H p * ((p : ℝ) ^ ε - 1)
        ≤ ∑ p ∈ Q, (8 / (p : ℝ)) * (2 * (Real.log p / Real.log Y)) := by
          refine sum_le_sum fun p hp => ?_
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).one_lt.le
          have : (0 : ℝ) ≤ (p : ℝ) ^ ε - 1 := by
            have := Real.one_le_rpow hp1 hε; linarith
          exact mul_le_mul (gen_hFun_le a c (hQp p hp)) (hpe p hp) this (by positivity)
      _ = (16 / Real.log Y) * ∑ p ∈ Q, Real.log p / p := by
          rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
      _ ≤ (16 / Real.log Y) * (Real.log Y + Real.log 4) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) ?_) (hM1 Y)
          intro p hp hpq
          have hp1 : (1 : ℝ) ≤ p := by
            exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_lt.le
          exact div_nonneg (Real.log_nonneg hp1) (by linarith)
      _ ≤ 48 := by
          have h4 : Real.log 4 ≤ 2 * Real.log Y := by
            have : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            have : Real.log 2 ≤ Real.log Y := Real.log_le_log (by norm_num) (by linarith)
            linarith
          rw [div_mul_eq_mul_div, div_le_iff₀ hlY]; nlinarith
  have hprod_tail : ∏ p ∈ Q, (1 + H p * (p : ℝ) ^ ε)
      ≤ (∏ p ∈ Q, (1 + H p)) * Real.exp 48 := by
    calc ∏ p ∈ Q, (1 + H p * (p : ℝ) ^ ε)
        ≤ ∏ p ∈ Q, ((1 + H p) * Real.exp (H p * ((p : ℝ) ^ ε - 1))) := by
          refine prod_le_prod (fun p hp => by
            have := hH0 p hp; positivity) fun p hp => ?_
          have h0 := hH0 p hp
          have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).one_lt.le
          have hb : 1 ≤ (p : ℝ) ^ ε := Real.one_le_rpow hp1 hε
          have := Real.add_one_le_exp (H p * ((p : ℝ) ^ ε - 1))
          nlinarith [mul_nonneg h0 (by linarith : (0 : ℝ) ≤ (p : ℝ) ^ ε - 1)]
      _ = (∏ p ∈ Q, (1 + H p)) * Real.exp (∑ p ∈ Q, H p * ((p : ℝ) ^ ε - 1)) := by
          rw [prod_mul_distrib, Real.exp_sum]
      _ ≤ (∏ p ∈ Q, (1 + H p)) * Real.exp 48 :=
          mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr hsumtail)
            (prod_nonneg fun p hp => by have := hH0 p hp; linarith)
  have hzeps : (z : ℝ) ^ (-ε) ≤ Real.exp (-49) := by
    rw [Real.rpow_def_of_pos (by linarith), Real.exp_le_exp]
    simp only [ε]
    rw [mul_neg, mul_one_div, neg_le_neg_iff, le_div_iff₀ hlY]; linarith
  have hP0 : 0 ≤ ∏ p ∈ Q, (1 + H p) := prod_nonneg fun p hp => by have := hH0 p hp; linarith
  have he : Real.exp (-49) * Real.exp 48 ≤ 1 / 2 := by
    rw [← Real.exp_add]; norm_num
    have := Real.exp_one_gt_d9
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]; norm_num; linarith
  have ht : (z : ℝ) ^ (-ε) * ∏ p ∈ Q, (1 + H p * (p : ℝ) ^ ε)
      ≤ (1 / 2) * ∏ p ∈ Q, (1 + H p) := by
    calc (z : ℝ) ^ (-ε) * ∏ p ∈ Q, (1 + H p * (p : ℝ) ^ ε)
        ≤ Real.exp (-49) * ((∏ p ∈ Q, (1 + H p)) * Real.exp 48) :=
          mul_le_mul hzeps hprod_tail (prod_nonneg fun p hp => by
            have := hH0 p hp; positivity) (Real.exp_pos _).le
      _ = (Real.exp (-49) * Real.exp 48) * ∏ p ∈ Q, (1 + H p) := by ring
      _ ≤ (1 / 2) * ∏ p ∈ Q, (1 + H p) := mul_le_mul_of_nonneg_right he hP0
  linarith

/-- Euler-product lower bound for the general-offset sieve. -/
theorem gen_euler_ge (a c Y : ℕ) (hZ : 0 < genMod a c) :
    ((∏ p ∈ (Nat.primesLE Y).filter (fun p => 3 < p), (1 - 1 / (p : ℝ)))⁻¹) ^ 3 *
        ∏ p ∈ (genMod a c).primeFactors, (1 - 1 / (p : ℝ)) ^ 2
      ≤ ∏ p ∈ (Nat.primesLE Y).filter (fun p => 3 < p),
          (1 + hFun (fun p => (genOmega a c p : ℝ) / p) p) := by
  set Q := (Nat.primesLE Y).filter (fun p => 3 < p)
  have hQp : ∀ p ∈ Q, p.Prime := fun p hp => (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2
  set H : ℕ → ℝ := fun p => hFun (fun p => (genOmega a c p : ℝ) / p) p
  have hf : ∀ p ∈ Q, 0 ≤ 1 - 1 / (p : ℝ) := fun p hp => by
    have : (1 : ℝ) ≤ p := by exact_mod_cast (hQp p hp).one_lt.le
    rw [sub_nonneg, div_le_one (by linarith)]; exact this
  have step1 : ∏ p ∈ Q, ((1 - 1 / (p : ℝ))⁻¹ ^ 3 *
        (if p ∣ genMod a c then (1 - 1 / (p : ℝ)) ^ 2 else 1))
      ≤ ∏ p ∈ Q, (1 + H p) :=
    prod_le_prod (fun p hp => by
      have := hf p hp
      split_ifs <;> positivity) fun p hp => gen_one_add_hFun_ge a c (hQp p hp)
  rw [prod_mul_distrib, prod_pow, prod_inv_distrib] at step1
  refine le_trans ?_ step1
  refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg (inv_nonneg.mpr (prod_nonneg hf)) 3)
  rw [← prod_filter]
  have hsub : Q.filter (fun p => p ∣ genMod a c) ⊆ (genMod a c).primeFactors := fun p hp => by
    simp only [mem_filter] at hp
    exact Nat.mem_primeFactors.mpr ⟨hQp p hp.1, hp.2, hZ.ne'⟩
  rw [← prod_sdiff hsub]
  have h0 : 0 ≤ ∏ p ∈ Q.filter (fun p => p ∣ genMod a c), (1 - 1 / (p : ℝ)) ^ 2 :=
    prod_nonneg fun p _ => sq_nonneg _
  have h1 : ∏ p ∈ (genMod a c).primeFactors \ Q.filter (fun p => p ∣ genMod a c),
      (1 - 1 / (p : ℝ)) ^ 2 ≤ 1 := by
    refine prod_le_one (fun p _ => sq_nonneg _) (fun p hp => ?_)
    have hp' := Nat.prime_of_mem_primeFactors (mem_sdiff.mp hp).1
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp'.one_lt.le
    have hnn : 0 ≤ 1 - 1 / (p : ℝ) := by
      rw [sub_nonneg, div_le_one (by linarith)]; exact hp1
    have hle1 : 1 - 1 / (p : ℝ) ≤ 1 := by
      have : (0 : ℝ) ≤ 1 / (p : ℝ) := by positivity
      linarith
    nlinarith
  nlinarith

/-- Lower bound for `genG a c z * genSingularProduct a c` in terms of `(log z)^3`. -/
theorem exists_genGLowerBound :
    ∃ cst : ℝ, 0 < cst ∧ ∀ (a c : ℕ), 1 ≤ a → 1 ≤ c → ∀ z : ℕ, 2 ≤ z →
      cst * Real.log z ^ 3 ≤ genG a c z * genSingularProduct a c := by
  set M := 3 * Real.exp OMALib.Mertens.mertens2Const
  have hM : 0 < M := by have := Real.exp_pos OMALib.Mertens.mertens2Const; positivity
  set cst := min (1 / 350000 : ℝ) (1 / (16941456 * M ^ 3))
  refine ⟨cst, lt_min (by norm_num) (by positivity), fun a c ha hc z hz => ?_⟩
  set g : ℕ → ℝ := fun p => (genOmega a c p : ℝ) / p
  have hQp : ∀ p ∈ genQ z, p.Prime :=
    fun p hp => (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2
  have hgQ0 : ∀ p ∈ genQ z, 0 < g p := fun p hp =>
    div_pos (by exact_mod_cast genOmega_pos a c p) (by exact_mod_cast (hQp p hp).pos)
  have hgQ1 : ∀ p ∈ genQ z, g p < 1 := fun p hp => by
    have hp' := hQp p hp
    simp only [g]; rw [div_lt_one (by exact_mod_cast hp'.pos)]
    exact_mod_cast genOmega_lt a c p hp'
  have hG1 : 1 ≤ genG a c z := by
    have h := one_le_selbergG (Q := genQ z) (g := g) (D := levelFamily (genQ z) z)
      hgQ0 hgQ1 levelFamily_subset (empty_mem_levelFamily hz)
    unfold genG; linarith
  have hPP := one_le_genSingularProduct a c
  have hzR : (2 : ℝ) ≤ z := by exact_mod_cast hz
  have hlz : 0 < Real.log z := Real.log_pos (by linarith)
  have hmin1 : cst ≤ 1 / 350000 := min_le_left _ _
  have hmin2 : cst ≤ 1 / (16941456 * M ^ 3) := min_le_right _ _
  have hGP : 1 ≤ genG a c z * genSingularProduct a c := by nlinarith
  by_cases hbig : 98 * Real.log 2 ≤ Real.log z
  swap
  · push Not at hbig
    have hlz70 : Real.log z ≤ 70 := by linarith [Real.log_two_lt_d9]
    have hlz3 : Real.log z ^ 3 ≤ 350000 := by
      have : Real.log z ^ 3 ≤ 70 ^ 3 := pow_le_pow_left₀ hlz.le hlz70 3
      linarith
    calc cst * Real.log z ^ 3 ≤ (1 / 350000) * 350000 :=
          mul_le_mul hmin1 hlz3 (pow_nonneg hlz.le 3) (by norm_num)
      _ = 1 := by norm_num
      _ ≤ _ := hGP
  set y : ℝ := (z : ℝ) ^ ((1 : ℝ) / 49) with hydef
  have hy0 : 0 < y := Real.rpow_pos_of_pos (by linarith) _
  have hlogy : Real.log y = Real.log z / 49 := by
    rw [hydef, Real.log_rpow (by linarith)]; ring
  have hy4 : Real.log 4 ≤ Real.log y := by
    rw [hlogy, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; push_cast; linarith
  have hy4' : 4 ≤ y := by
    have := Real.exp_le_exp.mpr hy4
    rwa [Real.exp_log (by norm_num), Real.exp_log hy0] at this
  set Y := ⌊y⌋₊
  have hYle : (Y : ℝ) ≤ y := Nat.floor_le hy0.le
  have hYgt : y < Y + 1 := Nat.lt_floor_add_one y
  have hY3 : 3 ≤ Y := by
    have : (3 : ℝ) < Y := by linarith
    exact_mod_cast this.le
  have hYR : (3 : ℝ) ≤ Y := by exact_mod_cast hY3
  have hlY : 0 < Real.log Y := Real.log_pos (by linarith)
  have hlYup : Real.log Y ≤ Real.log z / 49 := by
    rw [← hlogy]; exact Real.log_le_log (by linarith) hYle
  have hlYlo : Real.log z / 98 ≤ Real.log Y := by
    have h1 : Real.log (y / 2) ≤ Real.log Y := Real.log_le_log (by linarith) (by linarith)
    rw [Real.log_div hy0.ne' (by norm_num), hlogy] at h1
    linarith
  have hYz : Y < z := by
    have h1 : Real.log Y < Real.log z := by linarith
    have := (Real.log_lt_log_iff (by linarith) (by linarith)).mp h1
    exact_mod_cast this
  set Q := (Nat.primesLE Y).filter (fun p => 3 < p) with hQdef
  have hhalf := gen_rankin_half a c z Y hY3 hYz hlYup OMALib.Mertens.sum_log_div_le_nat
  have hE := gen_euler_ge a c Y (genMod_pos a c ha hc)
  have hM3Y : ∏ p ∈ Q, (1 - 1 / (p : ℝ)) ≤ M / Real.log Y := by
    have hb := (OMALib.Mertens.prod_one_sub_inv_bounds (Y : ℝ) (by linarith)).2
    rw [Nat.floor_natCast] at hb
    have hset : Nat.primesLE Y \ Q = {2, 3} := by
      ext p
      simp only [hQdef, mem_sdiff, mem_filter, Nat.mem_primesLE, mem_insert, mem_singleton]
      constructor
      · rintro ⟨⟨hpY, hpp⟩, hnq⟩
        have hnot : ¬ (3 < p) := by
          intro h3
          exact hnq ⟨⟨hpY, hpp⟩, h3⟩
        have := hpp.two_le
        omega
      · rintro (rfl | rfl)
        · exact ⟨⟨by omega, Nat.prime_two⟩, by omega⟩
        · exact ⟨⟨by omega, Nat.prime_three⟩, by omega⟩
    have h2 : (1 - 1 / (2 : ℝ)) * (1 - 1 / (3 : ℝ)) * ∏ p ∈ Q, (1 - 1 / (p : ℝ))
        = (∏ x ∈ ({2, 3} : Finset ℕ), (1 - 1 / (x : ℝ))) * ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := by
      rw [Finset.prod_insert (by norm_num : (2 : ℕ) ∉ ({3} : Finset ℕ)),
        Finset.prod_singleton]
      norm_num
    have hsplit : (1 - 1 / (2 : ℝ)) * (1 - 1 / (3 : ℝ)) * ∏ p ∈ Q, (1 - 1 / (p : ℝ))
        = ∏ p ∈ Nat.primesLE Y, (1 - 1 / (p : ℝ)) := by
      rw [h2, hQdef, ← prod_sdiff (filter_subset (fun p => 3 < p) (Nat.primesLE Y)), hset]
    have hP : (1 - 1 / (2 : ℝ)) * (1 - 1 / (3 : ℝ)) * ∏ p ∈ Q, (1 - 1 / (p : ℝ))
        ≤ Real.exp OMALib.Mertens.mertens2Const / Real.log Y := by
      rw [hsplit]; exact hb
    have hP3 : ∏ p ∈ Q, (1 - 1 / (p : ℝ))
        ≤ 3 * (Real.exp OMALib.Mertens.mertens2Const / Real.log Y) := by
      nlinarith [hP, hlY]
    rw [show M = 3 * Real.exp OMALib.Mertens.mertens2Const from rfl, mul_div_assoc]
    exact hP3
  have hQpos : 0 < ∏ p ∈ Q, (1 - 1 / (p : ℝ)) := prod_pos fun p hp => by
    have hp1 : (1 : ℝ) < p := by
      exact_mod_cast (Nat.mem_primesLE.mp (mem_filter.mp hp).1).2.one_lt
    have : 1 / (p : ℝ) < 1 := by
      rw [div_lt_one (by linarith)]; exact hp1
    linarith
  have hinv : Real.log Y / M ≤ (∏ p ∈ Q, (1 - 1 / (p : ℝ)))⁻¹ := by
    rw [le_inv_comm₀ (by positivity) hQpos, inv_div]; exact hM3Y
  have hY3' : (Real.log z / 98) ^ 3 / M ^ 3 ≤ ((∏ p ∈ Q, (1 - 1 / (p : ℝ)))⁻¹) ^ 3 := by
    have : Real.log z / 98 / M ≤ (∏ p ∈ Q, (1 - 1 / (p : ℝ)))⁻¹ :=
      le_trans (div_le_div_of_nonneg_right hlYlo hM.le) hinv
    rw [← div_pow]; exact pow_le_pow_left₀ (by positivity) this 3
  have hD := prod_one_sub_sq_mul_ge_gen a c (genMod_pos a c ha hc)
  have hDpos : 0 ≤ ∏ p ∈ (genMod a c).primeFactors, (1 - 1 / (p : ℝ)) ^ 2 :=
    prod_nonneg fun p _ => sq_nonneg _
  have hfinal : (Real.log z / 98) ^ 3 / M ^ 3 * (1 / 18)
      ≤ genG a c z * genSingularProduct a c := by
    set A := (Real.log z / 98) ^ 3 / M ^ 3
    set P := ∏ p ∈ (genMod a c).primeFactors, (1 - 1 / (p : ℝ)) ^ 2
    set E := ∏ p ∈ Q, (1 + hFun g p)
    set PP := genSingularProduct a c
    have hA0 : 0 ≤ A := by positivity
    have hPP0 : 0 ≤ PP := by linarith
    have a1 : A * P ≤ E := le_trans (mul_le_mul_of_nonneg_right hY3' hDpos) hE
    have a2 : A * (1 / 9) ≤ A * (P * PP) := mul_le_mul_of_nonneg_left hD hA0
    have a3 : A * P * PP ≤ E * PP := mul_le_mul_of_nonneg_right a1 hPP0
    have a4 : 1 / 2 * E * PP ≤ genG a c z * PP := mul_le_mul_of_nonneg_right hhalf hPP0
    have e1 : A * P * PP = A * (P * PP) := by ring
    have e2 : 1 / 2 * E * PP = 1 / 2 * (E * PP) := by ring
    linarith
  have hc2 : cst * Real.log z ^ 3 ≤ (Real.log z / 98) ^ 3 / M ^ 3 * (1 / 18) := by
    have : (Real.log z / 98) ^ 3 / M ^ 3 * (1 / 18) =
        (1 / (16941456 * M ^ 3)) * Real.log z ^ 3 := by
      field_simp; ring
    rw [this]; exact mul_le_mul_of_nonneg_right hmin2 (pow_nonneg hlz.le 3)
  linarith

/-- Uniform Selberg upper bound for general-offset prime triples `(p, p + a, p + a + c)`. -/
theorem prime_triples_general_upper_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ (a c : ℕ), 1 ≤ a → 1 ≤ c → ∀ x : ℕ, 2 ≤ x →
      (((range (x + 1)).filter (fun p => p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime)).card : ℝ)
        ≤ C * ((x : ℝ) / Real.log x ^ 3) * genSingularProduct a c := by
  obtain ⟨cst, hc, hG⟩ := exists_genGLowerBound
  refine ⟨3456 + 8192 / cst, by positivity, fun a c ha hc' x hx => ?_⟩
  set PP := genSingularProduct a c
  have hPP : 1 ≤ PP := one_le_genSingularProduct a c
  have hxR : (2 : ℝ) ≤ x := by exact_mod_cast hx
  have hL : 0 < Real.log x := Real.log_pos (by linarith)
  have hL3 : 0 < Real.log x ^ 3 := pow_pos hL 3
  set cnt := (((range (x + 1)).filter
    (fun p => p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime)).card : ℝ)
  have hcnt0 : cnt ≤ x + 1 := by
    have := card_filter_le (range (x + 1))
      (fun p => p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime)
    rw [card_range] at this
    simp only [cnt]; exact_mod_cast this
  by_cases hbig : 65536 ≤ x
  · obtain ⟨z, hz2, hzrem, hlogz⟩ := exists_level_triple x hbig
    have hs := card_gen_triples_le_sieve a c x z hz2
    have hGz := hG a c ha hc' z hz2
    have hGpos : 0 < genG a c z := by
      have := one_le_selbergG (Q := genQ z)
        (g := fun p => (genOmega a c p : ℝ) / p) (D := levelFamily (genQ z) z)
        (fun p hp => div_pos (by exact_mod_cast genOmega_pos a c p)
          (by exact_mod_cast (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2.pos))
        (fun p hp => by
          have hp' := (Nat.mem_primesBelow.mp (mem_filter.mp hp).1).2
          rw [div_lt_one (by exact_mod_cast hp'.pos)]
          exact_mod_cast genOmega_lt a c p hp')
        levelFamily_subset (empty_mem_levelFamily hz2)
      unfold genG; linarith
    have hlz_pos : 0 < Real.log z := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hlz3 : Real.log x ^ 3 ≤ 4096 * Real.log z ^ 3 := by
      have hpow : Real.log x ^ 3 ≤ (16 * Real.log z) ^ 3 := pow_le_pow_left₀ hL.le hlogz 3
      rw [mul_pow] at hpow
      linarith
    have hmain : ((x : ℝ) + 1) / genG a c z
        ≤ (8192 / cst) * ((x : ℝ) / Real.log x ^ 3) * PP := by
      rw [div_le_iff₀ hGpos]
      have e : (8192 / cst) * ((x : ℝ) / Real.log x ^ 3) * PP * genG a c z
          = (8192 * x) / (cst * Real.log x ^ 3) * (genG a c z * PP) := by
        field_simp
      rw [e]
      have h1 : (8192 * (x : ℝ)) / (cst * Real.log x ^ 3) * (cst * Real.log z ^ 3)
          ≤ (8192 * x) / (cst * Real.log x ^ 3) * (genG a c z * PP) :=
        mul_le_mul_of_nonneg_left hGz (by positivity)
      refine le_trans ?_ h1
      rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
      have k1 : ((x : ℝ) + 1) * Real.log x ^ 3 ≤ (2 * x) * (4096 * Real.log z ^ 3) :=
        mul_le_mul (by linarith) hlz3 hL3.le (by linarith)
      have k2 := mul_le_mul_of_nonneg_left k1 hc.le
      nlinarith
    have hrem : (z : ℝ) + (z : ℝ) ^ 4 ≤ 256 * ((x : ℝ) / Real.log x ^ 3) * PP := by
      have : (z : ℝ) + (z : ℝ) ^ 4 ≤ 256 * ((x : ℝ) / Real.log x ^ 3) := by
        rw [mul_div_assoc', le_div_iff₀ hL3]; exact hzrem
      have h0 : 0 ≤ 256 * ((x : ℝ) / Real.log x ^ 3) := by positivity
      nlinarith
    have h0 : 0 ≤ ((x : ℝ) / Real.log x ^ 3) * PP := by positivity
    calc cnt ≤ z + (x + 1) / genG a c z + (z : ℝ) ^ 4 := hs
      _ ≤ 256 * ((x : ℝ) / Real.log x ^ 3) * PP +
          (8192 / cst) * ((x : ℝ) / Real.log x ^ 3) * PP := by linarith
      _ ≤ (3456 + 8192 / cst) * ((x : ℝ) / Real.log x ^ 3) * PP := by nlinarith
  · push Not at hbig
    have hxs : (x : ℝ) < 65536 := by exact_mod_cast hbig
    have hlog : Real.log x < 12 := by
      have h1 : Real.log x < Real.log 65536 := Real.log_lt_log (by linarith) hxs
      have h2 : Real.log (65536 : ℝ) = 16 * Real.log 2 := by
        rw [show (65536 : ℝ) = 2 ^ 16 by norm_num, Real.log_pow]; norm_num
      have := Real.log_two_lt_d9
      linarith
    have hLcube : Real.log x ^ 3 ≤ 1728 := by
      have : Real.log x ^ 3 ≤ 12 ^ 3 := pow_le_pow_left₀ hL.le hlog.le 3
      linarith
    have h1 : cnt ≤ 3456 * ((x : ℝ) / Real.log x ^ 3) := by
      rw [mul_div_assoc', le_div_iff₀ hL3]
      have : cnt * Real.log x ^ 3 ≤ (2 * x) * 1728 :=
        mul_le_mul (by linarith) hLcube hL3.le (by linarith)
      linarith
    have h0 : 0 ≤ ((x : ℝ) / Real.log x ^ 3) := by positivity
    have h2 : 0 ≤ 8192 / cst * ((x : ℝ) / Real.log x ^ 3) * PP := by positivity
    nlinarith

end OMALib.Sieve


/-!
# Erdős Problem 218 — Selberg ⟹ `H1`, with every auxiliary estimate proved in this file

This file imports the merged reduction `OMAReductions.R_Erdos218_erdos_218_variants_le_R1` and
`Mathlib`.  This section is the bridge from the general-offset Selberg upper-bound sieve for prime
triples to

`H1 : ∀ ε > 0, ∀ᶠ b, #(SmallNearTie b (Ythr b) (wthr b)) ≤ ε b`,

with every ingredient proved in this file:

```
    Selberg upper bound at x = p_b, uniform in the offsets
      (OMALib.Sieve.prime_triples_general_upper_bound, proved in this file)
      │   Shat a c ≪ (log log b)^3   — §12b, elementary, no Mertens theorem
      │   Chebyshev  p_b ≤ 18 b log b,   log b ≤ log p_b
      ▼
    #(TripleSetOff b a c) ≤ (10^6·18·10^6) · b (log log b)^3 / (log b)^2
      │   strip/diagonal count: ≤ (Y+1)(2w+1) = O((log b)^(11/6)) offset pairs
      ▼
    H1 :  ∀ ε > 0, ∀ᶠ b,  #(SmallNearTie b (Ythr b) (wthr b)) ≤ ε b
```

## The `Shat` factor bound is elementary

The singular-product factor is controlled without any Mertens-type theorem.  §12b proves

```
Shat a c = ∏_{p | m}(1 + 3/p) ≤ (∏_{p | m}(1 + 1/p))^3 ≤ (∑_{d ≤ m} 1/d)^3 ≤ (1 + log m)^3,
```

`m = 6·a·c·(a+c)`, and on the strip `1 ≤ a, c ≤ Ythr b` with `b ≥ 10^22` this is
`≤ 10^6 · (log log b)^3`.  The key elementary ingredients are `prod_one_add_inv_le_harmonic`
(product over the distinct prime divisors of `n` ≤ the harmonic sum up to `n`, via subset expansion
and uniqueness of prime factorisation) and Mathlib's `harmonic_le_one_add_log`.

## Reused material and credit

The `OMALib.Mertens` / `OMALib.Sieve` core is reused from @senamakel's Romanoff proof
`proofs/Erdos16.erdos_16.variant.romanoff.R1.H1.lean` (PR 2471), through @ivillar's
`proofs/BalancedPrimes.balanced_primes.R1.H2.lean`; this file ports it to general offsets and proves
the general-offset upper bound `prime_triples_general_upper_bound`.  The split of `H2` at `⌈(log (b+2))^(4/3)⌉` and the uniform
prime-triple sieve plan are @perturbedmuffin's (merged `R1` and erdosproblems.com forum thread
#1853); the AP-case Selberg template is @carterleffen's
(`proofs/Erdos218.erdos_218.variants.ge.R1.H2.lean`).

The transport layer below is shared with the step `Erdos218.erdos_218.variants.le.R1.H2.R1`:
`TripleSet`,
`SmallNearTie`, `nth_prime_strictMono`, `one_le_primeGap`, `nth_add_primeGap`,
`near_tie_count_le_triple_card`, `near_tie_density_zero_of_triple_count`, then `offsetStrip`,
`mem_offsetStrip`, `strip_count`, `TripleSetOff`, `tripleSet_subset_strip_biUnion`,
`triple_card_le_strip_mul`, `SieveInput`, `Ythr`, `wthr`, `H1` and the composition chain through
`H1_of_sieve_shape_loglog`.

Proved in this file: `log_nth_prime_ge`, the range threshold `(log b)^(16/3) ≤ b/20736` and
`Ythr b ≤ p_b^(1/4)` for `b ≥ 10^22`, the summation transport `offStrip_selberg_bound`,
`H1_of_pointwise_selberg`, `prime_triples_general_upper_bound`,
`prod_one_add_inv_le_harmonic`, `harmonic_range_le_log`, `one_add_three_div_le_cube`,
`Shat_le_log`, `Shat_le_loglog_cube`, `genSingularProduct_le_Shat` and the final bridges
`H1_of_selberg_only : hSel → H1` and `H1_unconditional : H1`.

The problem is Erdős #218 (erdosproblems.com/218).
-/

namespace OMA.Erdos218SelbergToH1

open Finset Filter
open scoped Topology

/- ## 1. Transport objects (the near-tie transport layer) -/

open Classical in
/-- The primes `p < p_b` that begin a prime triple `(p, p+a, p+a+c)` with offsets `a, c ≤ Y` and
`|c − a| ≤ w` (written as `c ≤ a + w ∧ a ≤ c + w` over `ℕ`). -/
noncomputable def TripleSet (b Y w : ℕ) : Finset ℕ :=
  (range (Nat.nth Nat.Prime b)).filter (fun p =>
    ∃ a c : ℕ, 1 ≤ a ∧ 1 ≤ c ∧ a ≤ Y ∧ c ≤ Y ∧ c ≤ a + w ∧ a ≤ c + w ∧
      Nat.Prime p ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a + c))

open Classical in
/-- The pairs `n < b` whose two consecutive gaps are at most `Y` and differ by at most `w`. -/
noncomputable def SmallNearTie (b Y w : ℕ) : Finset ℕ :=
  (range b).filter (fun n => primeGap n ≤ Y ∧ primeGap (n + 1) ≤ Y ∧
    primeGap (n + 1) ≤ primeGap n + w ∧ primeGap n ≤ primeGap (n + 1) + w)

theorem nth_prime_strictMono : StrictMono (Nat.nth Nat.Prime) :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

/-- Positive consecutive gaps: `1 ≤ d_n`. -/
theorem one_le_primeGap (n : ℕ) : 1 ≤ primeGap n := by
  have h : Nat.nth Nat.Prime n < Nat.nth Nat.Prime (n + 1) :=
    nth_prime_strictMono (Nat.lt_succ_self n)
  unfold primeGap
  omega

/-- `p_n + d_n = p_{n+1}`. -/
theorem nth_add_primeGap (n : ℕ) :
    Nat.nth Nat.Prime n + primeGap n = Nat.nth Nat.Prime (n + 1) := by
  have hmono : Nat.nth Nat.Prime n ≤ Nat.nth Nat.Prime (n + 1) :=
    Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_succ n)
  unfold primeGap
  omega

/-- **Transport.** The number of small near-ties below `b` is at most the number of primes below `p_b`
that start an admissible triple. -/
theorem near_tie_count_le_triple_card (b Y w : ℕ) :
    (SmallNearTie b Y w).card ≤ (TripleSet b Y w).card := by
  classical
  have hmem : ∀ n ∈ SmallNearTie b Y w, Nat.nth Nat.Prime n ∈ TripleSet b Y w := by
    intro n hn
    simp only [SmallNearTie, mem_filter, mem_range] at hn
    obtain ⟨hnb, h1, h2, h3, h4⟩ := hn
    have hp_lt : Nat.nth Nat.Prime n < Nat.nth Nat.Prime b := nth_prime_strictMono hnb
    have hp : Nat.Prime (Nat.nth Nat.Prime n) := Nat.prime_nth_prime n
    have hp1 : Nat.Prime (Nat.nth Nat.Prime n + primeGap n) := by
      rw [nth_add_primeGap n]; exact Nat.prime_nth_prime (n + 1)
    have hp2 : Nat.Prime (Nat.nth Nat.Prime n + primeGap n + primeGap (n + 1)) := by
      rw [nth_add_primeGap n, nth_add_primeGap (n + 1)]
      exact Nat.prime_nth_prime (n + 2)
    simp only [TripleSet, mem_filter, mem_range]
    exact ⟨hp_lt, primeGap n, primeGap (n + 1), one_le_primeGap n, one_le_primeGap (n + 1),
      h1, h2, h3, h4, hp, hp1, hp2⟩
  have hinj : ∀ x ∈ SmallNearTie b Y w, ∀ y ∈ SmallNearTie b Y w,
      Nat.nth Nat.Prime x = Nat.nth Nat.Prime y → x = y := by
    intro x _ y _ hxy
    exact nth_prime_strictMono.injective hxy
  have hcard : (SmallNearTie b Y w).card
      = ((SmallNearTie b Y w).image (fun n => Nat.nth Nat.Prime n)).card := by
    rw [Finset.card_image_of_injective]
    exact fun x y hxy => nth_prime_strictMono.injective hxy
  rw [hcard]
  exact Finset.card_le_card (fun p hp => by
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hp
    exact hmem n hn)

/-- **Density consequence.** A uniform bound `≤ ε b` (eventually, for every `ε > 0`) on the number of
admissible prime triples below `b` implies that the small near-ties below `b` have density zero. -/
theorem near_tie_density_zero_of_triple_count (Y w : ℕ → ℕ)
    (h : ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      (((TripleSet b (Y b) (w b)).card : ℝ) ≤ ε * b)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      (((SmallNearTie b (Y b) (w b)).card : ℝ) ≤ ε * b) := by
  intro ε hε
  filter_upwards [h ε hε] with b hb
  have hle : ((SmallNearTie b (Y b) (w b)).card : ℝ) ≤ ((TripleSet b (Y b) (w b)).card : ℝ) := by
    exact_mod_cast near_tie_count_le_triple_card b (Y b) (w b)
  exact hle.trans hb

/- ## 2. The strip count and the summation transport -/

/-- The set of admissible offset pairs `(a, c)` with `1 ≤ a, c ≤ Y` and `|c − a| ≤ w`. -/
def offsetStrip (Y w : ℕ) : Finset (ℕ × ℕ) :=
  (range (Y + 1) ×ˢ range (Y + 1)).filter
    (fun p : ℕ × ℕ => 1 ≤ p.1 ∧ 1 ≤ p.2 ∧ p.2 ≤ p.1 + w ∧ p.1 ≤ p.2 + w)

/-- Membership in the strip, in the shape used by `TripleSet`. -/
theorem mem_offsetStrip {Y w a c : ℕ} :
    (a, c) ∈ offsetStrip Y w ↔ 1 ≤ a ∧ 1 ≤ c ∧ a ≤ Y ∧ c ≤ Y ∧ c ≤ a + w ∧ a ≤ c + w := by
  classical
  simp only [offsetStrip, mem_filter, mem_product, mem_range]
  omega

/-- **Strip count.** The number of offset pairs `(a, c)` with `1 ≤ a, c ≤ Y` and `|c − a| ≤ w` is at
most `(Y + 1) * (2w + 1)`. The map `(a, c) ↦ (c, a + w − c)` injects the strip into
`{0,…,Y} × {0,…,2w}`. -/
theorem strip_count (Y w : ℕ) :
    (offsetStrip Y w).card ≤ (Y + 1) * (2 * w + 1) := by
  classical
  have key : ∀ p ∈ offsetStrip Y w,
      p.1 ≤ Y ∧ p.2 ≤ Y ∧ p.2 ≤ p.1 + w ∧ p.1 ≤ p.2 + w := by
    intro p hp
    obtain ⟨-, -, h1, h2, h3, h4⟩ := mem_offsetStrip.mp hp
    exact ⟨h1, h2, h3, h4⟩
  have hmap : ∀ p ∈ offsetStrip Y w,
      (p.2, p.1 + w - p.2) ∈ range (Y + 1) ×ˢ range (2 * w + 1) := by
    intro p hp
    obtain ⟨h1, h2, h2', h1'⟩ := key p hp
    simp only [mem_product, mem_range]
    omega
  have hinj : (offsetStrip Y w : Set (ℕ × ℕ)).InjOn
      (fun p : ℕ × ℕ => (p.2, p.1 + w - p.2)) := by
    intro p hp q hq hpq
    obtain ⟨p1, p2, hp2, hpp⟩ := key p hp
    obtain ⟨q1, q2, hq2, hqq⟩ := key q hq
    simp only [Prod.mk.injEq] at hpq
    obtain ⟨hc, hrest⟩ := hpq
    have hsum : p.1 + w - p.2 + p.2 = q.1 + w - q.2 + q.2 := by rw [hrest, hc]
    rw [Nat.sub_add_cancel hp2, Nat.sub_add_cancel hq2] at hsum
    have h1 : p.1 = q.1 := by omega
    exact Prod.ext h1 hc
  calc (offsetStrip Y w).card ≤ (range (Y + 1) ×ˢ range (2 * w + 1)).card :=
        Finset.card_le_card_of_injOn _ hmap hinj
    _ = (Y + 1) * (2 * w + 1) := by simp [Finset.card_product]

/-- The primes `p < p_b` that start the fixed prime triple `(p, p+a, p+a+c)`. -/
noncomputable def TripleSetOff (b a c : ℕ) : Finset ℕ :=
  (range (Nat.nth Nat.Prime b)).filter (fun p =>
    Nat.Prime p ∧ Nat.Prime (p + a) ∧ Nat.Prime (p + a + c))

/-- `TripleSet b Y w` is contained in the union of the fixed-offset triple sets `TripleSetOff b a c`
over the strip `offsetStrip Y w`. -/
theorem tripleSet_subset_strip_biUnion (b Y w : ℕ) :
    TripleSet b Y w ⊆ (offsetStrip Y w).biUnion (fun p : ℕ × ℕ => TripleSetOff b p.1 p.2) := by
  classical
  intro q hq
  simp only [TripleSet, mem_filter, mem_range] at hq
  obtain ⟨hqb, a, c, ha1, hc1, ha, hc, hca, hac, hp1, hp2, hp3⟩ := hq
  refine mem_biUnion.mpr ⟨(a, c), mem_offsetStrip.mpr ⟨ha1, hc1, ha, hc, hca, hac⟩, ?_⟩
  simp only [TripleSetOff, mem_filter, mem_range]
  exact ⟨hqb, hp1, hp2, hp3⟩

/-- **Summation transport.** If every fixed-offset triple count in the strip is at most `M`, then the
number of primes below `p_b` starting *some* admissible triple is at most `(Y + 1)(2w + 1) · M`. -/
theorem triple_card_le_strip_mul (b Y w M : ℕ)
    (hM : ∀ a c : ℕ, 1 ≤ a → 1 ≤ c → a ≤ Y → c ≤ Y → c ≤ a + w → a ≤ c + w →
      (TripleSetOff b a c).card ≤ M) :
    (TripleSet b Y w).card ≤ (Y + 1) * (2 * w + 1) * M := by
  classical
  have h1 : (TripleSet b Y w).card
      ≤ ((offsetStrip Y w).biUnion (fun p : ℕ × ℕ => TripleSetOff b p.1 p.2)).card :=
    Finset.card_le_card (tripleSet_subset_strip_biUnion b Y w)
  have h2 : ((offsetStrip Y w).biUnion (fun p : ℕ × ℕ => TripleSetOff b p.1 p.2)).card
      ≤ ∑ p ∈ offsetStrip Y w, (TripleSetOff b p.1 p.2).card :=
    Finset.card_biUnion_le
  have h3 : ∑ p ∈ offsetStrip Y w, (TripleSetOff b p.1 p.2).card
      ≤ (offsetStrip Y w).card * M := by
    calc ∑ p ∈ offsetStrip Y w, (TripleSetOff b p.1 p.2).card
        ≤ ∑ _p ∈ offsetStrip Y w, M := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨ha1, hc1, ha, hc, hca, hac⟩ := mem_offsetStrip.mp hp
          exact hM p.1 p.2 ha1 hc1 ha hc hca hac
      _ = (offsetStrip Y w).card * M := by simp [Finset.sum_const]
  have h4 : (offsetStrip Y w).card * M ≤ (Y + 1) * (2 * w + 1) * M :=
    Nat.mul_le_mul_right M (strip_count Y w)
  exact h1.trans (h2.trans (h3.trans h4))

/- ## 3. The named hypothesis shapes -/

/-- **The sieve input.** For every `ε > 0`, eventually in `b`, fewer than `ε b` primes `p < p_b` start
an admissible prime triple with offsets `a, c ≤ Y b` and `|c − a| ≤ w b`. -/
def SieveInput (Y w : ℕ → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
    (((TripleSet b (Y b) (w b)).card : ℝ) ≤ ε * b)

/- ## 4. The paper's thresholds -/

/-- `Y(b) = ⌈(log (b+2))^(4/3)⌉` — the large-gap cutoff of the paper-level argument
(`Y ≍ (log x)^(4/3)`). -/
noncomputable def Ythr (b : ℕ) : ℕ :=
  Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3))

/-- `w(b) = ⌈√(log b)⌉` — the near-tie window (`w = √(log x)`). -/
noncomputable def wthr (b : ℕ) : ℕ :=
  Nat.ceil (Real.sqrt (Real.log (b : ℝ)))

/-- The sieve hypothesis at the paper's thresholds. -/
def SieveInputPaper : Prop := SieveInput Ythr wthr

/-- **H1** (the small-near-tie density-zero statement) at the paper's thresholds: for every `ε > 0`
there are eventually fewer than `ε b` near-ties below `b`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
    (((SmallNearTie b (Ythr b) (wthr b)).card : ℝ) ≤ ε * b)

/- ## 5. Explicit elementary bounds on the thresholds -/

/-- `log b ≥ 1` for `b ≥ 3`. -/
theorem one_le_log {b : ℕ} (hb : 3 ≤ b) : (1 : ℝ) ≤ Real.log b := by
  have h3 : (1 : ℝ) ≤ Real.log 3 := by
    rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
    exact le_of_lt Real.exp_one_lt_three
  have hb3 : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  exact h3.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hb3)

/-- `log (b+2) ≤ 2 log b` for `b ≥ 2`, because `b + 2 ≤ b²`. -/
theorem log_succ_two_le_two_log {b : ℕ} (hb : 2 ≤ b) :
    Real.log ((b : ℝ) + 2) ≤ 2 * Real.log b := by
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hsq : (b : ℝ) + 2 ≤ (b : ℝ) ^ 2 := by
    have h2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    nlinarith [mul_nonneg (show (0 : ℝ) ≤ (b : ℝ) - 2 by linarith)
      (show (0 : ℝ) ≤ (b : ℝ) + 1 by linarith)]
  calc Real.log ((b : ℝ) + 2) ≤ Real.log ((b : ℝ) ^ 2) :=
        Real.log_le_log (by positivity) hsq
    _ = 2 * Real.log b := by
        rw [Real.log_pow]
        push_cast
        ring

/-- `2^(4/3) ≤ 4`, from monotonicity of `x ^ y` in the exponent at base `2 ≥ 1`. -/
theorem two_rpow_four_thirds_le : (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ 4 := by
  calc (2 : ℝ) ^ ((4 : ℝ) / 3) ≤ (2 : ℝ) ^ (2 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
          (by norm_num : (4 : ℝ) / 3 ≤ 2)
    _ = 4 := by rw [Real.rpow_two]; norm_num

/-- **The `Y` threshold is `O((log b)^(4/3))`**, with explicit constant `12`:
`Ythr b + 1 ≤ 12 (log b)^(4/3)` for `b ≥ 3`. -/
theorem Ythr_succ_le {b : ℕ} (hb : 3 ≤ b) :
    (Ythr b : ℝ) + 1 ≤ 12 * (Real.log b) ^ ((4 : ℝ) / 3) := by
  have hL1 : (1 : ℝ) ≤ Real.log b := one_le_log hb
  have hLpos : (0 : ℝ) < Real.log b := lt_of_lt_of_le one_pos hL1
  -- `log (b+2) ≥ 1`, hence its `4/3`-power is `≥ 1`.
  have hx1 : (1 : ℝ) ≤ (Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3) := by
    have hlog : (1 : ℝ) ≤ Real.log ((b : ℝ) + 2) := by
      have h3 : (1 : ℝ) ≤ Real.log 3 := by
        rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 3)]
        exact le_of_lt Real.exp_one_lt_three
      have hb5 : (3 : ℝ) ≤ (b : ℝ) + 2 := by
        have : (3 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
        linarith
      exact h3.trans (Real.log_le_log (by norm_num : (0 : ℝ) < 3) hb5)
    calc (1 : ℝ) = (1 : ℝ) ^ ((4 : ℝ) / 3) := (Real.one_rpow _).symm
      _ ≤ (Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3) :=
          Real.rpow_le_rpow zero_le_one hlog (by norm_num)
  have hYceil : (Ythr b : ℝ) < (Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3) + 1 := by
    have hnn : (0 : ℝ) ≤ (Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3) := le_trans zero_le_one hx1
    simpa [Ythr] using Nat.ceil_lt_add_one hnn
  -- `x + 2 ≤ 3x` for `x ≥ 1`.
  have h1 : (Ythr b : ℝ) + 1 ≤ 3 * (Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3) := by
    linarith
  have h2 : (Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)
      ≤ (2 * Real.log b) ^ ((4 : ℝ) / 3) := by
    refine Real.rpow_le_rpow (Real.log_nonneg (by linarith : (1 : ℝ) ≤ (b : ℝ) + 2))
      (log_succ_two_le_two_log (by omega)) (by norm_num)
  have h3 : (2 * Real.log b) ^ ((4 : ℝ) / 3)
      = (2 : ℝ) ^ ((4 : ℝ) / 3) * (Real.log b) ^ ((4 : ℝ) / 3) :=
    Real.mul_rpow (x := (2 : ℝ)) (y := Real.log b) (z := (4 : ℝ) / 3)
      (by norm_num) (le_of_lt hLpos)
  have h4 : (0 : ℝ) ≤ (Real.log b) ^ ((4 : ℝ) / 3) := Real.rpow_nonneg (le_of_lt hLpos) _
  calc (Ythr b : ℝ) + 1 ≤ 3 * (Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3) := h1
    _ ≤ 3 * (2 * Real.log b) ^ ((4 : ℝ) / 3) := by linarith
    _ = 3 * ((2 : ℝ) ^ ((4 : ℝ) / 3) * (Real.log b) ^ ((4 : ℝ) / 3)) := by rw [h3]
    _ ≤ 3 * (4 * (Real.log b) ^ ((4 : ℝ) / 3)) := by
        have h5 := two_rpow_four_thirds_le
        nlinarith
    _ = 12 * (Real.log b) ^ ((4 : ℝ) / 3) := by ring

/-- **The `w` threshold is `O((log b)^(1/2))`**, with explicit constant `5`:
`2 wthr b + 1 ≤ 5 √(log b)` for `b ≥ 3`. -/
theorem wthr_two_mul_succ_le {b : ℕ} (hb : 3 ≤ b) :
    2 * (wthr b : ℝ) + 1 ≤ 5 * Real.sqrt (Real.log b) := by
  have hL1 : (1 : ℝ) ≤ Real.log b := one_le_log hb
  have hsqrt : (1 : ℝ) ≤ Real.sqrt (Real.log b) := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt hL1
  have hw : (wthr b : ℝ) < Real.sqrt (Real.log b) + 1 := by
    have h := Nat.ceil_lt_add_one (Real.sqrt_nonneg (Real.log b))
    simpa [wthr] using h
  linarith

/- ## 6. The analytic core: `M b ≪ b/(log b)²` forces the strip product `≪ b/(log b)^(1/6)` -/

/-- The constant `C/(log b)^(1/6)` tends to `0`: `log b → ∞` and `x ↦ x^(-1/6) → 0` at `+∞`. -/
theorem tendsto_const_div_log_rpow (C : ℝ) :
    Tendsto (fun b : ℕ => C / (Real.log (b : ℝ)) ^ ((1 : ℝ) / 6)) atTop (𝓝 0) := by
  have hlog : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hpow : Tendsto (fun b : ℕ => (Real.log (b : ℝ)) ^ (-((1 : ℝ) / 6))) atTop (𝓝 0) := by
    have h := tendsto_rpow_neg_atTop (y := (1 : ℝ) / 6) (by norm_num)
    exact h.comp hlog
  have hmul : Tendsto (fun b : ℕ => C * (Real.log (b : ℝ)) ^ (-((1 : ℝ) / 6)))
      atTop (𝓝 (C * 0)) := tendsto_const_nhds.mul hpow
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop 1] with b hb
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
  have hLnn : (0 : ℝ) ≤ Real.log (b : ℝ) := Real.log_nonneg hb1
  rw [Real.rpow_neg hLnn ((1 : ℝ) / 6)]
  ring

/-- **The strip product with explicit constants.** If `M b ≤ C b/(log b)²` eventually, then
`(Ythr b + 1)(2 wthr b + 1) M b ≤ 60 C b/(log b)^(1/6)` eventually.

The constant `60 = 12 · 5` is the product of the two explicit threshold constants
(`Ythr b + 1 ≤ 12 (log b)^(4/3)`, `2 wthr b + 1 ≤ 5 √(log b)`), and the exponents combine as
`4/3 + 1/2 = 11/6 = 2 - 1/6`. -/
theorem strip_product_bound (M : ℕ → ℕ) (C : ℝ) (hC : 0 < C)
    (hshape : ∀ᶠ b : ℕ in atTop, (M b : ℝ) ≤ C * b / (Real.log b) ^ 2) :
    ∀ᶠ b : ℕ in atTop,
      ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * (M b : ℝ)
        ≤ 60 * C * b / (Real.log b) ^ ((1 : ℝ) / 6) := by
  filter_upwards [Filter.eventually_ge_atTop 3, hshape] with b hb hMb
  have hL1 : (1 : ℝ) ≤ Real.log b := one_le_log hb
  have hLpos : (0 : ℝ) < Real.log b := lt_of_lt_of_le one_pos hL1
  have hY := Ythr_succ_le hb
  have hw := wthr_two_mul_succ_le hb
  have hwnn : (0 : ℝ) ≤ 2 * (wthr b : ℝ) + 1 := by positivity
  have hBig1 : (0 : ℝ) ≤ 12 * (Real.log b) ^ ((4 : ℝ) / 3) := by positivity
  have hBig : (0 : ℝ) ≤ (12 * (Real.log b) ^ ((4 : ℝ) / 3)) * (5 * Real.sqrt (Real.log b)) :=
    mul_nonneg hBig1 (by positivity)
  have hCb : (0 : ℝ) ≤ C * b / (Real.log b) ^ 2 := by positivity
  have hstep : ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) ≤
      (12 * (Real.log b) ^ ((4 : ℝ) / 3)) * (5 * Real.sqrt (Real.log b)) :=
    mul_le_mul hY hw hwnn hBig1
  have hstep2 : ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * (M b : ℝ) ≤
      (12 * (Real.log b) ^ ((4 : ℝ) / 3)) * (5 * Real.sqrt (Real.log b)) *
        (C * b / (Real.log b) ^ 2) :=
    mul_le_mul hstep hMb (by positivity) hBig
  refine hstep2.trans_eq ?_
  rw [Real.sqrt_eq_rpow]
  have hpow : (Real.log b) ^ ((4 : ℝ) / 3) * (Real.log b) ^ ((1 : ℝ) / 2)
      = (Real.log b) ^ ((11 : ℝ) / 6) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hsq : (Real.log b) ^ ((11 : ℝ) / 6) / (Real.log b) ^ 2
      = ((Real.log b) ^ ((1 : ℝ) / 6))⁻¹ := by
    have hsplit : (Real.log b) ^ 2
        = (Real.log b) ^ ((11 : ℝ) / 6) * (Real.log b) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add hLpos]
      norm_num
    rw [hsplit]
    have hne : (Real.log b) ^ ((11 : ℝ) / 6) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos hLpos _)
    field_simp
  have key : (12 * (Real.log b) ^ ((4 : ℝ) / 3)) * (5 * (Real.log b) ^ ((1 : ℝ) / 2)) *
        (C * b / (Real.log b) ^ 2)
      = 60 * C * b * ((Real.log b) ^ ((4 : ℝ) / 3) * (Real.log b) ^ ((1 : ℝ) / 2) /
          (Real.log b) ^ 2) := by ring
  rw [key, hpow, hsq]
  ring

/-- **`M b ≪ b/(log b)²` ⟹ the strip product is `≤ ε b` eventually, for every `ε > 0`.** -/
theorem strip_product_tendsto_of_shape (M : ℕ → ℕ) (C : ℝ) (hC : 0 < C)
    (hshape : ∀ᶠ b : ℕ in atTop, (M b : ℝ) ≤ C * b / (Real.log b) ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * (M b : ℝ) ≤ ε * b := by
  intro ε hε
  have h0 : Tendsto (fun b : ℕ => 60 * C / (Real.log (b : ℝ)) ^ ((1 : ℝ) / 6))
      atTop (𝓝 0) := tendsto_const_div_log_rpow (60 * C)
  have hev : ∀ᶠ b : ℕ in atTop, 60 * C / (Real.log (b : ℝ)) ^ ((1 : ℝ) / 6) ≤ ε :=
    Filter.Tendsto.eventually_le_const hε h0
  filter_upwards [strip_product_bound M C hC hshape, hev] with b hb hbε
  calc ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * (M b : ℝ)
      ≤ 60 * C * b / (Real.log b) ^ ((1 : ℝ) / 6) := hb
    _ = (60 * C / (Real.log b) ^ ((1 : ℝ) / 6)) * b := by ring
    _ ≤ ε * b := mul_le_mul_of_nonneg_right hbε (by positivity)

/- ## 7. The composition brick -/

/-- **The composition brick: a uniform pointwise triple bound `M(b)` gives `SieveInput`.** Given, for
every `b`, the pointwise bound `#(TripleSetOff b a c) ≤ M b` on every fixed-offset triple count in the
strip `1 ≤ a, c ≤ Ythr b`, `|c − a| ≤ wthr b`, and given that the strip product `(Y+1)(2w+1) M b` is
`≤ ε b` eventually for every `ε > 0`, the smooth triple count itself is `≤ ε b` eventually. -/
theorem strip_product_tendsto (M : ℕ → ℕ)
    (hprod : ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * (M b : ℝ) ≤ ε * b)
    (hM : ∀ b a c : ℕ, 1 ≤ a → 1 ≤ c → a ≤ Ythr b → c ≤ Ythr b →
      c ≤ a + wthr b → a ≤ c + wthr b → ((TripleSetOff b a c).card : ℝ) ≤ (M b : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      ((TripleSet b (Ythr b) (wthr b)).card : ℝ) ≤ ε * b := by
  intro ε hε
  filter_upwards [hprod ε hε] with b hb
  have hnat : (TripleSet b (Ythr b) (wthr b)).card
      ≤ (Ythr b + 1) * (2 * wthr b + 1) * M b :=
    triple_card_le_strip_mul b (Ythr b) (wthr b) (M b) (fun a c ha hc haY hcY hca hac => by
      exact_mod_cast hM b a c ha hc haY hcY hca hac)
  have hcast : (((Ythr b + 1) * (2 * wthr b + 1) * M b : ℕ) : ℝ)
      = ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * (M b : ℝ) := by
    push_cast
    ring
  have hreal : ((TripleSet b (Ythr b) (wthr b)).card : ℝ)
      ≤ ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * (M b : ℝ) := by
    rw [← hcast]
    exact_mod_cast hnat
  exact hreal.trans hb

/-- **The concrete sufficient shape: `M b ≤ C b/(log b)²` suffices.** This is the statement that pins
the required size of the pointwise sieve bound: any uniform bound of the shape `C b/(log b)²` (for any
constant `C > 0`) yields `SieveInput` at the paper's thresholds `Y = ⌈(log(b+2))^(4/3)⌉`,
`w = ⌈√(log b)⌉`. -/
theorem sieve_bound_shape_suffices (M : ℕ → ℕ) (C : ℝ) (hC : 0 < C)
    (hshape : ∀ᶠ b : ℕ in atTop, (M b : ℝ) ≤ C * b / (Real.log b) ^ 2)
    (hM : ∀ b a c : ℕ, 1 ≤ a → 1 ≤ c → a ≤ Ythr b → c ≤ Ythr b →
      c ≤ a + wthr b → a ≤ c + wthr b → ((TripleSetOff b a c).card : ℝ) ≤ (M b : ℝ)) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      ((TripleSet b (Ythr b) (wthr b)).card : ℝ) ≤ ε * b :=
  strip_product_tendsto M (strip_product_tendsto_of_shape M C hC hshape) hM

/-- `sieve_bound_shape_suffices`, restated as `SieveInput`. -/
theorem sieveInput_of_shape (M : ℕ → ℕ) (C : ℝ) (hC : 0 < C)
    (hshape : ∀ᶠ b : ℕ in atTop, (M b : ℝ) ≤ C * b / (Real.log b) ^ 2)
    (hM : ∀ b a c : ℕ, 1 ≤ a → 1 ≤ c → a ≤ Ythr b → c ≤ Ythr b →
      c ≤ a + wthr b → a ≤ c + wthr b → ((TripleSetOff b a c).card : ℝ) ≤ (M b : ℝ)) :
    SieveInputPaper :=
  sieve_bound_shape_suffices M C hC hshape hM

/-- **`H1` pinned.** A uniform pointwise triple bound `M b ≤ C b/(log b)²` implies the small-near-tie
density-zero statement `H1` consumed by the frozen reduction. -/
theorem H1_of_sieve_shape (M : ℕ → ℕ) (C : ℝ) (hC : 0 < C)
    (hshape : ∀ᶠ b : ℕ in atTop, (M b : ℝ) ≤ C * b / (Real.log b) ^ 2)
    (hM : ∀ b a c : ℕ, 1 ≤ a → 1 ≤ c → a ≤ Ythr b → c ≤ Ythr b →
      c ≤ a + wthr b → a ≤ c + wthr b → ((TripleSetOff b a c).card : ℝ) ≤ (M b : ℝ)) :
    H1 :=
  near_tie_density_zero_of_triple_count Ythr wthr
    (sieve_bound_shape_suffices M C hC hshape hM)


/- ## 9. The general factor version: the honest Selberg bound carries `(log log b)^3` -/

/-- **Strip product with a factor.** If `M b ≤ C b g(b)/(log b)²` eventually and `g ≥ 0` eventually, then
`(Ythr b + 1)(2 wthr b + 1) M b ≤ 60 C b g(b)/(log b)^(1/6)` eventually. Taking `g ≡ 1` recovers
`strip_product_bound`; taking `g(b) = (log log b)^3` accepts the shape in which the Selberg sieve
actually delivers the pointwise bound (the factor `∏_{p | 6ac(a+c)}(1+3/p) ≪ (log log b)^3`). -/
theorem strip_product_bound_gen (M : ℕ → ℕ) (C : ℝ) (g : ℕ → ℝ) (hC : 0 < C)
    (hg0 : ∀ᶠ b : ℕ in atTop, 0 ≤ g b)
    (hshape : ∀ᶠ b : ℕ in atTop, (M b : ℝ) ≤ C * b * g b / (Real.log b) ^ 2) :
    ∀ᶠ b : ℕ in atTop,
      ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * (M b : ℝ)
        ≤ 60 * C * b * g b / (Real.log b) ^ ((1 : ℝ) / 6) := by
  filter_upwards [Filter.eventually_ge_atTop 3, hshape, hg0] with b hb hMb hgb
  have hL1 : (1 : ℝ) ≤ Real.log b := one_le_log hb
  have hLpos : (0 : ℝ) < Real.log b := lt_of_lt_of_le one_pos hL1
  have hY := Ythr_succ_le hb
  have hw := wthr_two_mul_succ_le hb
  have hwnn : (0 : ℝ) ≤ 2 * (wthr b : ℝ) + 1 := by positivity
  have hBig1 : (0 : ℝ) ≤ 12 * (Real.log b) ^ ((4 : ℝ) / 3) := by positivity
  have hBig : (0 : ℝ) ≤ (12 * (Real.log b) ^ ((4 : ℝ) / 3)) * (5 * Real.sqrt (Real.log b)) :=
    mul_nonneg hBig1 (by positivity)
  have hCb : (0 : ℝ) ≤ C * b * g b / (Real.log b) ^ 2 := by positivity
  have hstep : ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) ≤
      (12 * (Real.log b) ^ ((4 : ℝ) / 3)) * (5 * Real.sqrt (Real.log b)) :=
    mul_le_mul hY hw hwnn hBig1
  have hstep2 : ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * (M b : ℝ) ≤
      (12 * (Real.log b) ^ ((4 : ℝ) / 3)) * (5 * Real.sqrt (Real.log b)) *
        (C * b * g b / (Real.log b) ^ 2) :=
    mul_le_mul hstep hMb (by positivity) hBig
  refine hstep2.trans_eq ?_
  rw [Real.sqrt_eq_rpow]
  have hpow : (Real.log b) ^ ((4 : ℝ) / 3) * (Real.log b) ^ ((1 : ℝ) / 2)
      = (Real.log b) ^ ((11 : ℝ) / 6) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hsq : (Real.log b) ^ ((11 : ℝ) / 6) / (Real.log b) ^ 2
      = ((Real.log b) ^ ((1 : ℝ) / 6))⁻¹ := by
    have hsplit : (Real.log b) ^ 2
        = (Real.log b) ^ ((11 : ℝ) / 6) * (Real.log b) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add hLpos]
      norm_num
    rw [hsplit]
    have hne : (Real.log b) ^ ((11 : ℝ) / 6) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos hLpos _)
    field_simp
  have key : (12 * (Real.log b) ^ ((4 : ℝ) / 3)) * (5 * (Real.log b) ^ ((1 : ℝ) / 2)) *
        (C * b * g b / (Real.log b) ^ 2)
      = 60 * C * b * g b *
          ((Real.log b) ^ ((4 : ℝ) / 3) * (Real.log b) ^ ((1 : ℝ) / 2) /
            (Real.log b) ^ 2) := by ring
  rw [key, hpow, hsq]
  ring

/-- **The general sufficient shape.** If `M b ≤ C b g(b)/(log b)²` eventually with `g ≥ 0` and
`g(b)/(log b)^(1/6) → 0`, then the strip product is `≤ ε b` eventually for every `ε > 0`. -/
theorem strip_product_tendsto_of_shape_gen (M : ℕ → ℕ) (C : ℝ) (g : ℕ → ℝ) (hC : 0 < C)
    (hg0 : ∀ᶠ b : ℕ in atTop, 0 ≤ g b)
    (hg : Tendsto (fun b : ℕ => g b / (Real.log (b : ℝ)) ^ ((1 : ℝ) / 6)) atTop (𝓝 0))
    (hshape : ∀ᶠ b : ℕ in atTop, (M b : ℝ) ≤ C * b * g b / (Real.log b) ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * (M b : ℝ) ≤ ε * b := by
  intro ε hε
  have hc : 0 < 60 * C := by positivity
  have hev : ∀ᶠ b : ℕ in atTop, g b / (Real.log b) ^ ((1 : ℝ) / 6) ≤ ε / (60 * C) :=
    Filter.Tendsto.eventually_le_const (by positivity : (0 : ℝ) < ε / (60 * C)) hg
  filter_upwards [strip_product_bound_gen M C g hC hg0 hshape, hev] with b hb hbε
  calc ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * (M b : ℝ)
      ≤ 60 * C * b * g b / (Real.log b) ^ ((1 : ℝ) / 6) := hb
    _ = (60 * C * (g b / (Real.log b) ^ ((1 : ℝ) / 6))) * b := by ring
    _ ≤ ε * b := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h' : 60 * C * (g b / (Real.log b) ^ ((1 : ℝ) / 6)) ≤ 60 * C * (ε / (60 * C)) :=
          mul_le_mul_of_nonneg_left hbε (le_of_lt hc)
        have heq : 60 * C * (ε / (60 * C)) = ε := by field_simp
        linarith

/-- `(log log b)^3 / (log b)^(1/6) → 0`. -/
theorem tendsto_loglog_cube_div_log_rpow :
    Tendsto (fun b : ℕ => (Real.log (Real.log (b : ℝ))) ^ 3 /
      (Real.log (b : ℝ)) ^ ((1 : ℝ) / 6)) atTop (𝓝 0) := by
  have hlit : (fun t : ℝ => (Real.log t) ^ (3 : ℝ)) =o[atTop] fun t : ℝ => t ^ ((1 : ℝ) / 6) :=
    isLittleO_log_rpow_rpow_atTop 3 (by norm_num)
  have hdiv : Tendsto (fun t : ℝ => (Real.log t) ^ (3 : ℝ) / t ^ ((1 : ℝ) / 6))
      atTop (𝓝 0) := hlit.tendsto_div_nhds_zero
  have hlog : Tendsto (fun b : ℕ => Real.log (b : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have h1 : Tendsto (fun b : ℕ => (Real.log (Real.log (b : ℝ))) ^ (3 : ℝ) /
      (Real.log (b : ℝ)) ^ ((1 : ℝ) / 6)) atTop (𝓝 0) := hdiv.comp hlog
  refine h1.congr' ?_
  filter_upwards with b
  norm_num [Real.rpow_natCast]

/-- **`H1` from the honest Selberg shape.** A uniform pointwise triple bound of the shape
`M b ≤ C b (log log b)^3/(log b)²` (the shape delivered by the Selberg upper-bound sieve with
`∏_{p | 6ac(a+c)}(1 + 3/p) ≪ (log log b)^3`) implies `H1`: the `(log log b)^3` factor is harmless
against the `(log b)^(1/6)` margin. -/
theorem H1_of_sieve_shape_loglog (M : ℕ → ℕ) (C : ℝ) (hC : 0 < C)
    (hshape : ∀ᶠ b : ℕ in atTop,
      (M b : ℝ) ≤ C * b * (Real.log (Real.log (b : ℝ))) ^ 3 / (Real.log b) ^ 2)
    (hM : ∀ b a c : ℕ, 1 ≤ a → 1 ≤ c → a ≤ Ythr b → c ≤ Ythr b →
      c ≤ a + wthr b → a ≤ c + wthr b → ((TripleSetOff b a c).card : ℝ) ≤ (M b : ℝ)) :
    H1 :=
  near_tie_density_zero_of_triple_count Ythr wthr
    (strip_product_tendsto M
      (strip_product_tendsto_of_shape_gen M C (fun b : ℕ => (Real.log (Real.log (b : ℝ))) ^ 3)
        hC (by
          filter_upwards [Filter.eventually_ge_atTop 3] with b hb
          have h1 : (1 : ℝ) ≤ Real.log b := one_le_log hb
          have h0 : (0 : ℝ) ≤ Real.log (Real.log (b : ℝ)) := Real.log_nonneg h1
          positivity)
        tendsto_loglog_cube_div_log_rpow hshape)
      hM)


/- ## 10. Chebyshev `p_N ≤ 18 N log N` and `log b ≤ log p_b` -/

/-- **Chebyshev's bound**: `p_N ≤ 18 N log N` for `N ≥ 3` (the constant `18` is the one the
strip count consumes; for `N = 1` the analogous statement is false since `log 1 = 0 < p_1 = 3`). -/
theorem nth_prime_le_eighteen_mul (N : ℕ) (hN : 3 ≤ N) :
    (Nat.nth Nat.Prime N : ℝ) ≤ 18 * N * Real.log N := by
  set X := Nat.nth Nat.Prime N with hX
  have hX4 : 4 ≤ X := by have := Nat.add_two_le_nth_prime N; omega
  have hpi : Nat.primeCounting X = N + 1 :=
    Nat.count_nth_succ_of_infinite Nat.infinite_setOfPred_prime N
  have hcheb := Chebyshev.pi_ge X
  rw [hpi] at hcheb
  have hX0 : (0 : ℝ) < X := by exact_mod_cast (show 0 < X by omega)
  have hX4r : (4 : ℝ) ≤ X := by exact_mod_cast hX4
  have hl2 : (0.69 : ℝ) < Real.log 2 := by have := Real.log_two_gt_d9; linarith
  have hlX0 : 0 < Real.log X := Real.log_pos (by exact_mod_cast (show 1 < X by omega))
  have hN0 : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN3 : (3 : ℝ) ≤ N := by exact_mod_cast hN
  have h0 : (X : ℝ) * Real.log 2 - Real.log (X + 1) ≤ (N + 1) * Real.log X := by
    rw [div_le_iff₀ hlX0] at hcheb; push_cast at hcheb; linarith
  have hl1 : Real.log ((X : ℝ) + 1) ≤ 2 * Real.log X := by
    have : (X : ℝ) + 1 ≤ (X : ℝ) ^ 2 := by nlinarith
    calc Real.log ((X : ℝ) + 1) ≤ Real.log ((X : ℝ) ^ 2) := Real.log_le_log (by positivity) this
      _ = 2 * Real.log X := by rw [Real.log_pow]; push_cast; ring
  have h1 : (X : ℝ) * Real.log 2 ≤ (2 * N + 2) * Real.log X := by nlinarith
  have hsX : Real.log X ≤ 2 * Real.sqrt X := by
    have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
    have := Real.log_le_sub_one_of_pos hs0
    rw [Real.log_sqrt hX0.le] at this
    linarith
  have hsq : Real.sqrt X ≤ 6 * N := by
    have hs0 : 0 < Real.sqrt X := Real.sqrt_pos.2 hX0
    have hXs : (X : ℝ) = Real.sqrt X * Real.sqrt X := (Real.mul_self_sqrt hX0.le).symm
    have : Real.sqrt X * Real.sqrt X * 0.69 ≤ (2 * N + 2) * (2 * Real.sqrt X) := by
      rw [← hXs]
      calc (X : ℝ) * 0.69 ≤ X * Real.log 2 := by gcongr
        _ ≤ (2 * N + 2) * Real.log X := h1
        _ ≤ (2 * N + 2) * (2 * Real.sqrt X) := by gcongr
    nlinarith
  have hXN : (X : ℝ) ≤ 36 * (N : ℝ) ^ 2 := by
    have := Real.mul_self_sqrt hX0.le
    nlinarith [Real.sqrt_nonneg (X : ℝ)]
  have hlN : 1 ≤ Real.log N := by
    rw [Real.le_log_iff_exp_le hN0]; have := Real.exp_one_lt_d9; linarith
  have hlogX : Real.log X ≤ 6 * Real.log N := by
    have hNN : (36 : ℝ) * (N : ℝ) ^ 2 ≤ (N : ℝ) ^ 6 := by
      have h3 : (81 : ℝ) ≤ (N : ℝ) ^ 4 := by
        have : (9 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
        nlinarith
      have : (N : ℝ) ^ 6 = (N : ℝ) ^ 4 * (N : ℝ) ^ 2 := by ring
      rw [this]; nlinarith [sq_nonneg (N : ℝ)]
    calc Real.log X ≤ Real.log ((N : ℝ) ^ 6) := Real.log_le_log hX0 (hXN.trans hNN)
      _ = 6 * Real.log N := by rw [Real.log_pow]; push_cast; ring
  have h2 : (X : ℝ) * 0.69 ≤ (2 * N + 2) * (6 * Real.log N) := by
    calc (X : ℝ) * 0.69 ≤ X * Real.log 2 := by gcongr
      _ ≤ (2 * N + 2) * Real.log X := h1
      _ ≤ (2 * N + 2) * (6 * Real.log N) := by gcongr
  nlinarith

/-- `b ≤ p_b` (indeed `b + 2 ≤ p_b`), hence `log b ≤ log p_b` for `b ≥ 1`. -/
theorem log_nth_prime_ge {b : ℕ} (hb : 1 ≤ b) :
    Real.log (b : ℝ) ≤ Real.log (Nat.nth Nat.Prime b : ℝ) := by
  have hb0 : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hle : (b : ℝ) ≤ (Nat.nth Nat.Prime b : ℝ) := by
    have h : b ≤ Nat.nth Nat.Prime b := by
      have := Nat.add_two_le_nth_prime b; omega
    exact_mod_cast h
  exact Real.log_le_log hb0 hle

/- ## 11. The explicit offset-range threshold `Ythr b ≤ p_b^(1/4)` -/

/-- **The elementary range inequality.** For `b ≥ 10^22`,
`20736 · (log b)^(16/3) ≤ b` (where `20736 = 12^4`). Proof: `log b ≤ (32/3) b^(3/32)` gives
`(log b)^(16/3) ≤ (32/3)^(16/3) √b ≤ 11^6 √b`, and `√b ≥ 10^11 ≫ 20736·11^6`. -/
theorem log_pow_sixteen_thirds_mul_le {b : ℕ} (hb : 10 ^ 22 ≤ b) :
    20736 * (Real.log (b : ℝ)) ^ ((16 : ℝ) / 3) ≤ (b : ℝ) := by
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by
    have : 1 ≤ b := by omega
    exact_mod_cast this
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hlog0 : (0 : ℝ) ≤ Real.log (b : ℝ) := Real.log_nonneg hb1
  have hstep1 : Real.log (b : ℝ) ≤ (32 / 3) * (b : ℝ) ^ ((3 : ℝ) / 32) := by
    have h := Real.log_le_rpow_div hb0.le (by norm_num : (0 : ℝ) < (3 : ℝ) / 32)
    calc Real.log (b : ℝ) ≤ (b : ℝ) ^ ((3 : ℝ) / 32) / ((3 : ℝ) / 32) := h
      _ = (32 / 3) * (b : ℝ) ^ ((3 : ℝ) / 32) := by
          rw [div_eq_mul_inv, show ((3 : ℝ) / 32)⁻¹ = 32 / 3 by norm_num, mul_comm]
  have hstep2 : (Real.log (b : ℝ)) ^ ((16 : ℝ) / 3)
      ≤ ((32 / 3) * (b : ℝ) ^ ((3 : ℝ) / 32)) ^ ((16 : ℝ) / 3) :=
    Real.rpow_le_rpow hlog0 hstep1 (by norm_num)
  have hRHS : ((32 / 3) * (b : ℝ) ^ ((3 : ℝ) / 32)) ^ ((16 : ℝ) / 3)
      = (32 / 3) ^ ((16 : ℝ) / 3) * (b : ℝ) ^ ((1 : ℝ) / 2) := by
    rw [Real.mul_rpow (by norm_num : (0 : ℝ) ≤ (32 : ℝ) / 3)
      (Real.rpow_nonneg hb0.le _)]
    rw [← Real.rpow_mul hb0.le]
    rw [show (3 : ℝ) / 32 * ((16 : ℝ) / 3) = (1 : ℝ) / 2 by norm_num]
  have hconst : (32 / 3 : ℝ) ^ ((16 : ℝ) / 3) ≤ (11 : ℝ) ^ ((6 : ℝ)) := by
    have h1 : (32 / 3 : ℝ) ^ ((16 : ℝ) / 3) ≤ (11 : ℝ) ^ ((16 : ℝ) / 3) :=
      Real.rpow_le_rpow (by norm_num) (by norm_num) (by norm_num)
    exact h1.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 11)
      (by norm_num : (16 : ℝ) / 3 ≤ (6 : ℝ)))
  have hnum : 20736 * (32 / 3 : ℝ) ^ ((16 : ℝ) / 3) ≤ (10 : ℝ) ^ 11 := by
    have h11 : (11 : ℝ) ^ ((6 : ℝ)) = 1771561 := by norm_num
    have h2 : (20736 : ℝ) * 1771561 ≤ (10 : ℝ) ^ 11 := by norm_num
    nlinarith [hconst, h11, h2]
  have hb22 : (10 : ℝ) ^ 22 ≤ (b : ℝ) := by exact_mod_cast hb
  have hsqrt : (10 : ℝ) ^ 11 ≤ Real.sqrt (b : ℝ) := by
    have h10 : (0 : ℝ) ≤ (10 : ℝ) ^ 11 := by positivity
    have h := Real.sqrt_le_sqrt hb22
    have hsq : Real.sqrt ((10 : ℝ) ^ 22) = (10 : ℝ) ^ 11 := by
      rw [show (10 : ℝ) ^ 22 = ((10 : ℝ) ^ 11) ^ 2 by norm_num, Real.sqrt_sq h10]
    rwa [hsq] at h
  have hmul : 20736 * (Real.log (b : ℝ)) ^ ((16 : ℝ) / 3)
      ≤ 20736 * ((32 / 3) ^ ((16 : ℝ) / 3) * (b : ℝ) ^ ((1 : ℝ) / 2)) := by
    have h := hstep2
    rw [hRHS] at h
    exact mul_le_mul_of_nonneg_left h (by norm_num)
  rw [← Real.sqrt_eq_rpow] at hmul
  calc 20736 * (Real.log (b : ℝ)) ^ ((16 : ℝ) / 3)
      ≤ 20736 * ((32 / 3) ^ ((16 : ℝ) / 3) * Real.sqrt (b : ℝ)) := hmul
    _ = (20736 * (32 / 3) ^ ((16 : ℝ) / 3)) * Real.sqrt (b : ℝ) := by ring
    _ ≤ (10 : ℝ) ^ 11 * Real.sqrt (b : ℝ) :=
        mul_le_mul_of_nonneg_right hnum (Real.sqrt_nonneg _)
    _ ≤ Real.sqrt (b : ℝ) * Real.sqrt (b : ℝ) := by
        nlinarith [Real.sqrt_nonneg (b : ℝ)]
    _ = (b : ℝ) := Real.mul_self_sqrt hb0.le

/-- **The range threshold.** For `b ≥ 10^22` the paper's `Y`-threshold fits in the classical
Selberg offset range `a ≤ x^(1/4)` at `x = p_b`: `Ythr b ≤ p_b^(1/4)`. -/
theorem Ythr_le_nth_rpow_quarter {b : ℕ} (hb : 10 ^ 22 ≤ b) :
    (Ythr b : ℝ) ≤ (Nat.nth Nat.Prime b : ℝ) ^ ((1 : ℝ) / 4) := by
  have hb3 : 3 ≤ b := by omega
  have hb1 : (1 : ℝ) ≤ (b : ℝ) := by
    have : 1 ≤ b := by omega
    exact_mod_cast this
  have hb0 : (0 : ℝ) < (b : ℝ) := by linarith
  have hlog0 : (0 : ℝ) ≤ Real.log (b : ℝ) := Real.log_nonneg hb1
  have hY := Ythr_succ_le (b := b) hb3
  have hY' : (Ythr b : ℝ) ≤ 12 * (Real.log (b : ℝ)) ^ ((4 : ℝ) / 3) := by linarith
  have hlogpow_eq : (Real.log (b : ℝ)) ^ ((4 : ℝ) / 3)
      = ((Real.log (b : ℝ)) ^ ((16 : ℝ) / 3)) ^ ((1 : ℝ) / 4) := by
    rw [← Real.rpow_mul hlog0]
    norm_num
  have hlog_le : (Real.log (b : ℝ)) ^ ((4 : ℝ) / 3) ≤ (b : ℝ) ^ ((1 : ℝ) / 4) / 12 := by
    rw [hlogpow_eq]
    have h16 := log_pow_sixteen_thirds_mul_le hb
    have hle : (Real.log (b : ℝ)) ^ ((16 : ℝ) / 3) ≤ (b : ℝ) / 20736 := by
      rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 20736)]
      linarith
    have hnonneg : (0 : ℝ) ≤ (Real.log (b : ℝ)) ^ ((16 : ℝ) / 3) :=
      Real.rpow_nonneg hlog0 _
    have h := Real.rpow_le_rpow hnonneg hle (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
    have hdiv : ((b : ℝ) / 20736) ^ ((1 : ℝ) / 4)
        = (b : ℝ) ^ ((1 : ℝ) / 4) / (20736 : ℝ) ^ ((1 : ℝ) / 4) :=
      Real.div_rpow hb0.le (by norm_num) ((1 : ℝ) / 4)
    rw [hdiv] at h
    have h20736 : (20736 : ℝ) ^ ((1 : ℝ) / 4) = 12 := by
      have h12 : (20736 : ℝ) = (12 : ℝ) ^ (4 : ℕ) := by norm_num
      rw [h12, ← Real.rpow_natCast (x := (12 : ℝ)) (n := 4)]
      rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 12),
        show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 4) = 1 by norm_num, Real.rpow_one]
    rw [h20736] at h
    exact h
  have hquarter : (b : ℝ) ^ ((1 : ℝ) / 4)
      ≤ (Nat.nth Nat.Prime b : ℝ) ^ ((1 : ℝ) / 4) := by
    have hb_le : (b : ℝ) ≤ (Nat.nth Nat.Prime b : ℝ) := by
      have h : b ≤ Nat.nth Nat.Prime b := by
        have := Nat.add_two_le_nth_prime b; omega
      exact_mod_cast h
    exact Real.rpow_le_rpow hb0.le hb_le (by norm_num)
  calc (Ythr b : ℝ) ≤ 12 * (Real.log (b : ℝ)) ^ ((4 : ℝ) / 3) := hY'
    _ ≤ 12 * ((b : ℝ) ^ ((1 : ℝ) / 4) / 12) := by linarith
    _ = (b : ℝ) ^ ((1 : ℝ) / 4) := by ring
    _ ≤ (Nat.nth Nat.Prime b : ℝ) ^ ((1 : ℝ) / 4) := hquarter

/- ## 12. The Selberg singular factor `Shat` -/

/-- The always-positive singular factor `∏_{p | 6ac(a+c)} (1 + 3/p)` of the pointwise Selberg
bound. -/
noncomputable def Shat (a c : ℕ) : ℝ :=
  ∏ p ∈ (6 * a * c * (a + c)).primeFactors, (1 + 3 / (p : ℝ))

/-- The local factor `1 + 3/p` is at least `1` (for every `p`; for `p = 0` the convention
`3/0 = 0` in `ℝ` applies). -/
theorem one_add_three_div_ge_one (p : ℕ) : 1 ≤ 1 + 3 / (p : ℝ) := by
  have : 0 ≤ 3 / (p : ℝ) := by positivity
  linarith

/-- `Shat ≥ 0` for all offsets. -/
theorem Shat_nonneg (a c : ℕ) : 0 ≤ Shat a c := by
  unfold Shat
  exact Finset.prod_nonneg fun p _ => by
    have := one_add_three_div_ge_one p
    linarith

/- ## 12b. The Mertens-type factor bound `Shat ≪ (log log b)^3`, proved elementarily

The bound `Shat a c ≤ C (log log b)^3` is a theorem of this file, with an explicit absolute
constant, by the elementary chain

  `Shat a c = ∏_{p | m}(1 + 3/p) ≤ (∏_{p | m}(1 + 1/p))^3 ≤ (∑_{d ≤ m} 1/d)^3 ≤ (1 + log m)^3`,
  `m = 6·a·c·(a+c)`.

The middle inequality is the classical "product over prime divisors ≤ harmonic sum" bound: after
expanding the product over subsets (`Finset.prod_one_add`) the terms are `1/d` for the squarefree
divisors `d | m`, and distinct subsets give distinct divisors by unique prime factorisation.  The
last inequality is mathlib's `harmonic_le_one_add_log`. -/

/-- **Product over the prime divisors is at most the harmonic sum.**  For `n ≥ 1`,
`∏_{p | n} (1 + 1/p) ≤ ∑_{d=0}^{n} 1/d`.

Expand with `Finset.prod_one_add` into `∑_{t ⊆ n.primeFactors} 1/∏_{p∈t} p`.  The map
`t ↦ ∏_{p∈t} p` is injective on subsets of the (pairwise distinct) prime factors — this is
uniqueness of prime factorisation, read off prime-by-prime via `Prime.dvd_finsetProd_iff` — and
every value is a nonzero divisor of `n`, hence lies in `{0,…,n}`.  Comparing the sum over the image
with the sum over `{0,…,n}` (all terms nonnegative) gives the claim. -/
theorem prod_one_add_inv_le_harmonic (n : ℕ) (hn : 1 ≤ n) :
    ∏ p ∈ n.primeFactors, (1 + 1 / (p : ℝ))
      ≤ ∑ d ∈ Finset.range (n + 1), 1 / (d : ℝ) := by
  classical
  set S : Finset ℕ := n.primeFactors with hS
  have hSprime : ∀ p ∈ S, p.Prime := fun p hp =>
    Nat.prime_of_mem_primeFactors (hS ▸ hp)
  -- Step 1: expand the product over subsets.
  have hexp : ∏ p ∈ S, (1 + 1 / (p : ℝ))
      = ∑ t ∈ S.powerset, 1 / ((∏ p ∈ t, p : ℕ) : ℝ) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    simp only [one_div, Finset.prod_inv_distrib, Nat.cast_prod]
  -- Step 2: `t ↦ ∏_{p∈t} p` is injective on the powerset.
  have hinj : Set.InjOn (fun t : Finset ℕ => ∏ p ∈ t, p) (S.powerset : Set (Finset ℕ)) := by
    intro t ht u hu htu
    have ht' : t ⊆ S := Finset.mem_powerset.mp ht
    have hu' : u ⊆ S := Finset.mem_powerset.mp hu
    have htp : ∀ a ∈ t, a.Prime := fun a ha => hSprime a (ht' ha)
    have hup : ∀ a ∈ u, a.Prime := fun a ha => hSprime a (hu' ha)
    have hmem : ∀ (v : Finset ℕ), (∀ a ∈ v, a.Prime) →
        ∀ q : ℕ, q.Prime → (q ∣ ∏ p ∈ v, p ↔ q ∈ v) := by
      intro v hv q hq
      rw [hq.prime.dvd_finsetProd_iff (fun p => p)]
      constructor
      · rintro ⟨a, ha, hqa⟩
        have ha' := hv a ha
        have hqeq : a = q := (ha'.dvd_iff_eq hq.ne_one).mp hqa
        rwa [hqeq] at ha
      · intro hqv
        exact ⟨q, hqv, dvd_rfl⟩
    refine Finset.ext fun q => ?_
    by_cases hq : q.Prime
    · have h1 := hmem t htp q hq
      have h2 := hmem u hup q hq
      have htu' : ∏ p ∈ t, p = ∏ p ∈ u, p := htu
      rw [← h1, htu', h2]
    · have hqt : q ∉ t := fun h => hq (htp q h)
      have hqu : q ∉ u := fun h => hq (hup q h)
      simp [hqt, hqu]
  -- Step 3: the image lies in `{0,…,n}`.
  have hprod_dvd : ∏ p ∈ S, p ∣ n := by
    simpa only [hS] using Nat.prod_primeFactors_dvd n
  have hprodS_le : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
  have hsub : S.powerset.image (fun t => ∏ p ∈ t, p) ⊆ Finset.range (n + 1) := by
    intro d hd
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hd
    have ht' : t ⊆ S := Finset.mem_powerset.mp ht
    have hle : ∏ p ∈ t, p ≤ ∏ p ∈ S, p :=
      Finset.prod_le_prod_of_subset_of_one_le' ht' (fun p hp _ => by
        have := (hSprime p hp).two_le
        omega)
    rw [Finset.mem_range]
    exact Nat.lt_succ_of_le (hle.trans hprodS_le)
  calc ∏ p ∈ S, (1 + 1 / (p : ℝ))
      = ∑ t ∈ S.powerset, 1 / ((∏ p ∈ t, p : ℕ) : ℝ) := hexp
    _ = ∑ d ∈ S.powerset.image (fun t => ∏ p ∈ t, p), 1 / (d : ℝ) := by
        rw [Finset.sum_image hinj]
    _ ≤ ∑ d ∈ Finset.range (n + 1), 1 / (d : ℝ) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub fun d _ _ => ?_
        exact div_nonneg zero_le_one (Nat.cast_nonneg d)

/-- The harmonic sum over `{0,…,n}` is at most `1 + log n` (the `d = 0` term is `0`). -/
theorem harmonic_range_le_log (n : ℕ) :
    (∑ d ∈ Finset.range (n + 1), 1 / (d : ℝ)) ≤ 1 + Real.log (n : ℝ) := by
  rw [Finset.sum_range_succ']
  simp only [Nat.cast_zero, div_zero, add_zero]
  have hharm : (∑ x ∈ Finset.range n, 1 / ((x + 1 : ℕ) : ℝ)) = ((harmonic n : ℚ) : ℝ) := by
    rw [harmonic]
    push_cast
    simp [one_div]
  rw [hharm]
  exact harmonic_le_one_add_log n

/-- **The local comparison** `1 + 3/p ≤ (1 + 1/p)^3` for a prime `p`. -/
theorem one_add_three_div_le_cube {p : ℕ} (hp : p.Prime) :
    1 + 3 / (p : ℝ) ≤ (1 + 1 / (p : ℝ)) ^ 3 := by
  have hp0 : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hcube : (1 + 1 / (p : ℝ)) ^ 3
      = 1 + 3 / (p : ℝ) + 3 / (p : ℝ) ^ 2 + 1 / (p : ℝ) ^ 3 := by
    field_simp
    ring
  rw [hcube]
  have h1 : (0 : ℝ) ≤ 3 / (p : ℝ) ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ 1 / (p : ℝ) ^ 3 := by positivity
  linarith

/-- **The elementary Mertens-type bound.**  For `1 ≤ a, c`,
`Shat a c ≤ (1 + log (6·a·c·(a+c)))^3`. -/
theorem Shat_le_log (a c : ℕ) (ha : 1 ≤ a) (hc : 1 ≤ c) :
    Shat a c ≤ (1 + Real.log ((6 * a * c * (a + c) : ℕ) : ℝ)) ^ 3 := by
  have hm1 : 1 ≤ 6 * a * c * (a + c) := by
    have ha0 : 0 < a := ha
    have hc0 : 0 < c := hc
    have hac0 : 0 < a + c := by omega
    have hpos : 0 < 6 * a * c * (a + c) := by positivity
    omega
  have hstep1 : Shat a c
      ≤ (∏ p ∈ (6 * a * c * (a + c)).primeFactors, (1 + 1 / (p : ℝ))) ^ 3 := by
    rw [Shat, ← Finset.prod_pow]
    refine Finset.prod_le_prod (fun p _ => ?_) (fun p hp => ?_)
    · positivity
    · exact one_add_three_div_le_cube (Nat.prime_of_mem_primeFactors hp)
  have hstep2 : (∏ p ∈ (6 * a * c * (a + c)).primeFactors, (1 + 1 / (p : ℝ)))
      ≤ 1 + Real.log ((6 * a * c * (a + c) : ℕ) : ℝ) :=
    (prod_one_add_inv_le_harmonic _ hm1).trans (harmonic_range_le_log _)
  have hprod_nn : (0 : ℝ)
      ≤ ∏ p ∈ (6 * a * c * (a + c)).primeFactors, (1 + 1 / (p : ℝ)) := by
    refine Finset.prod_nonneg fun p _ => ?_
    positivity
  calc Shat a c
      ≤ (∏ p ∈ (6 * a * c * (a + c)).primeFactors, (1 + 1 / (p : ℝ))) ^ 3 := hstep1
    _ ≤ (1 + Real.log ((6 * a * c * (a + c) : ℕ) : ℝ)) ^ 3 :=
        pow_le_pow_left₀ hprod_nn hstep2 3

/-- **The `Shat` bound on the strip, with an absolute constant.**  For `b ≥ 10^22` and
`1 ≤ a, c ≤ Ythr b`, `Shat a c ≤ 10^6 · (log log b)^3`. -/
theorem Shat_le_loglog_cube {b a c : ℕ} (hb : 10 ^ 22 ≤ b)
    (ha : 1 ≤ a) (hc : 1 ≤ c) (haY : a ≤ Ythr b) (hcY : c ≤ Ythr b) :
    Shat a c ≤ (10 ^ 6 : ℝ) * (Real.log (Real.log (b : ℝ))) ^ 3 := by
  have hb3 : 3 ≤ b := by omega
  have hbpos : (0 : ℝ) < (b : ℝ) := by
    have : 0 < b := by omega
    exact_mod_cast this
  set L : ℝ := Real.log (b : ℝ) with hLdef
  have hL1 : (1 : ℝ) ≤ L := one_le_log hb3
  have hLpos : (0 : ℝ) < L := lt_of_lt_of_le one_pos hL1
  -- `log b ≥ 44`, hence `log log b ≥ 1`.
  have hL44 : (44 : ℝ) ≤ L := by
    rw [hLdef]
    have hbge : ((10 : ℝ) ^ 22) ≤ (b : ℝ) := by exact_mod_cast hb
    have hmono : Real.log ((10 : ℝ) ^ 22) ≤ Real.log (b : ℝ) :=
      Real.log_le_log (by positivity) hbge
    rw [Real.log_pow] at hmono
    have hlog10 : (2 : ℝ) ≤ Real.log 10 := by
      rw [Real.le_log_iff_exp_le (by norm_num : (0 : ℝ) < 10)]
      have he1 : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_three
      have hepos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by
        rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
      have : Real.exp 2 ≤ 10 := by
        rw [h2]
        nlinarith
      exact this
    have h2 : (22 : ℝ) * 2 ≤ (22 : ℝ) * Real.log 10 :=
      mul_le_mul_of_nonneg_left hlog10 (by norm_num)
    norm_num at hmono
    nlinarith [hmono, h2]
  have ht1 : (1 : ℝ) ≤ Real.log L := by
    rw [Real.le_log_iff_exp_le hLpos]
    have he : Real.exp 1 ≤ 3 := le_of_lt Real.exp_one_lt_three
    linarith
  -- `L^(4/3) ≤ L^2` since `L ≥ 1`.
  have hLrpow : L ^ ((4 : ℝ) / 3) ≤ L ^ 2 := by
    have h := Real.rpow_le_rpow_of_exponent_le hL1 (by norm_num : (4 : ℝ) / 3 ≤ 2)
    rwa [Real.rpow_two] at h
  -- Offset bounds.
  have haA : (a : ℝ) ≤ 12 * L ^ 2 := by
    have h1 : (a : ℝ) ≤ (Ythr b : ℝ) := by exact_mod_cast haY
    have h2 : (Ythr b : ℝ) + 1 ≤ 12 * L ^ ((4 : ℝ) / 3) := Ythr_succ_le hb3
    have h3 : (12 : ℝ) * L ^ ((4 : ℝ) / 3) ≤ 12 * L ^ 2 := by linarith
    linarith
  have hcA : (c : ℝ) ≤ 12 * L ^ 2 := by
    have h1 : (c : ℝ) ≤ (Ythr b : ℝ) := by exact_mod_cast hcY
    have h2 : (Ythr b : ℝ) + 1 ≤ 12 * L ^ ((4 : ℝ) / 3) := Ythr_succ_le hb3
    have h3 : (12 : ℝ) * L ^ ((4 : ℝ) / 3) ≤ 12 * L ^ 2 := by linarith
    linarith
  have hacA : ((a + c : ℕ) : ℝ) ≤ 24 * L ^ 2 := by
    push_cast
    linarith
  -- The modulus `6ac(a+c)`.
  have hm_bound : ((6 * a * c * (a + c) : ℕ) : ℝ) ≤ 20736 * L ^ 6 := by
    have hL2nn : (0 : ℝ) ≤ L ^ 2 := by positivity
    calc ((6 * a * c * (a + c) : ℕ) : ℝ)
        = 6 * (a : ℝ) * (c : ℝ) * ((a + c : ℕ) : ℝ) := by push_cast; ring
      _ ≤ 6 * (12 * L ^ 2) * (12 * L ^ 2) * (24 * L ^ 2) := by gcongr
      _ = 20736 * L ^ 6 := by ring
  have hmpos : (0 : ℝ) < ((6 * a * c * (a + c) : ℕ) : ℝ) := by
    have : 0 < 6 * a * c * (a + c) := by
      have ha0 : 0 < a := ha
      have hc0 : 0 < c := hc
      have hac0 : 0 < a + c := by omega
      positivity
    exact_mod_cast this
  have hlogm : Real.log ((6 * a * c * (a + c) : ℕ) : ℝ) ≤ Real.log (20736 * L ^ 6) :=
    Real.log_le_log hmpos hm_bound
  have hlog_split : Real.log (20736 * L ^ 6) = Real.log (20736 : ℝ) + 6 * Real.log L := by
    rw [Real.log_mul (by norm_num) (pow_ne_zero 6 hLpos.ne')]
    rw [Real.log_pow]
    push_cast
    ring
  have hlog20736 : Real.log (20736 : ℝ) ≤ 44 := by
    have h12 : Real.log (20736 : ℝ) = 4 * Real.log 12 := by
      rw [show (20736 : ℝ) = 12 ^ 4 by norm_num, Real.log_pow]
      push_cast
      ring
    have hlog12 : Real.log (12 : ℝ) ≤ 11 := by
      have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 12)
      linarith
    rw [h12]
    linarith
  have h1log : 1 + Real.log ((6 * a * c * (a + c) : ℕ) : ℝ) ≤ 100 * Real.log L := by
    have hle := hlogm.trans_eq hlog_split
    nlinarith
  have hcube : (1 + Real.log ((6 * a * c * (a + c) : ℕ) : ℝ)) ^ 3
      ≤ (100 * Real.log L) ^ 3 := by
    have h0 : (0 : ℝ) ≤ 1 + Real.log ((6 * a * c * (a + c) : ℕ) : ℝ) := by
      have h1m : (1 : ℝ) ≤ ((6 * a * c * (a + c) : ℕ) : ℝ) := by
        have : (1 : ℕ) ≤ 6 * a * c * (a + c) := by
          have ha0 : 0 < a := ha
          have hc0 : 0 < c := hc
          have hac0 : 0 < a + c := by omega
          have hpos : 0 < 6 * a * c * (a + c) := by positivity
          omega
        exact_mod_cast this
      have := Real.log_nonneg h1m
      linarith
    exact pow_le_pow_left₀ h0 h1log 3
  calc Shat a c
      ≤ (1 + Real.log ((6 * a * c * (a + c) : ℕ) : ℝ)) ^ 3 := Shat_le_log a c ha hc
    _ ≤ (100 * Real.log L) ^ 3 := hcube
    _ = (10 ^ 6 : ℝ) * (Real.log L) ^ 3 := by ring

/- ## 13. The conversion `x = p_b` → `b` -/

/-- **The conversion.** If the pointwise Selberg bound is quoted at `x = p_b` in the `Shat` form,
and the Mertens-type factor hypothesis `Shat a c ≤ C (log log b)^3` holds, then the pointwise bound
has the `b`-shape consumed by the composition brick:
`#(TripleSetOff b a c) ≤ (10^6·18·C) · b (log log b)^3 / (log b)^2`.

The two Chebyshev inputs are `p_b ≤ 18 b log b` (§10) and `log b ≤ log p_b` (§10); the constants
`10^6·18` are explicit and `C` is the constant of `hShat`. -/
theorem offStrip_selberg_bound (K C : ℝ) (hK : 0 < K) (b a c : ℕ) (hb : 10 ^ 22 ≤ b)
    (hSel : ((TripleSetOff b a c).card : ℝ)
      ≤ (K : ℝ) * (Nat.nth Nat.Prime b : ℝ)
          / (Real.log (Nat.nth Nat.Prime b : ℝ)) ^ 3 * Shat a c)
    (hShat : Shat a c ≤ C * (Real.log (Real.log (b : ℝ))) ^ 3) :
    ((TripleSetOff b a c).card : ℝ)
      ≤ (K * 18 * C) * (b : ℝ) * (Real.log (Real.log (b : ℝ))) ^ 3
          / (Real.log (b : ℝ)) ^ 2 := by
  have hb3 : 3 ≤ b := by omega
  have hbpos : (0 : ℝ) < (b : ℝ) := by
    have : 0 < b := by omega
    exact_mod_cast this
  have hlogb1 : (1 : ℝ) ≤ Real.log (b : ℝ) := one_le_log hb3
  have hlogbpos : (0 : ℝ) < Real.log (b : ℝ) := lt_of_lt_of_le one_pos hlogb1
  have hp_ge : (b : ℝ) ≤ (Nat.nth Nat.Prime b : ℝ) := by
    have h : b ≤ Nat.nth Nat.Prime b := by
      have := Nat.add_two_le_nth_prime b; omega
    exact_mod_cast h
  have hlogp_ge : Real.log (b : ℝ) ≤ Real.log (Nat.nth Nat.Prime b : ℝ) :=
    Real.log_le_log hbpos hp_ge
  have hlogp1 : (1 : ℝ) ≤ Real.log (Nat.nth Nat.Prime b : ℝ) := le_trans hlogb1 hlogp_ge
  have hp_le : (Nat.nth Nat.Prime b : ℝ) ≤ 18 * (b : ℝ) * Real.log (b : ℝ) :=
    nth_prime_le_eighteen_mul b hb3
  have hlog3_le : (Real.log (b : ℝ)) ^ 3 ≤ (Real.log (Nat.nth Nat.Prime b : ℝ)) ^ 3 :=
    pow_le_pow_left₀ (le_of_lt hlogbpos) hlogp_ge 3
  have hquot : (Nat.nth Nat.Prime b : ℝ) / (Real.log (Nat.nth Nat.Prime b : ℝ)) ^ 3
      ≤ 18 * (b : ℝ) / (Real.log (b : ℝ)) ^ 2 := by
    rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (Real.log (Nat.nth Nat.Prime b : ℝ)) ^ 3)
      (by positivity : (0 : ℝ) < (Real.log (b : ℝ)) ^ 2)]
    calc (Nat.nth Nat.Prime b : ℝ) * (Real.log (b : ℝ)) ^ 2
        ≤ (18 * (b : ℝ) * Real.log (b : ℝ)) * (Real.log (b : ℝ)) ^ 2 :=
          mul_le_mul_of_nonneg_right hp_le (by positivity)
      _ = 18 * (b : ℝ) * (Real.log (b : ℝ)) ^ 3 := by ring
      _ ≤ 18 * (b : ℝ) * (Real.log (Nat.nth Nat.Prime b : ℝ)) ^ 3 :=
          mul_le_mul_of_nonneg_left hlog3_le (by positivity)
  calc ((TripleSetOff b a c).card : ℝ)
      ≤ (K : ℝ) * (Nat.nth Nat.Prime b : ℝ)
          / (Real.log (Nat.nth Nat.Prime b : ℝ)) ^ 3 * Shat a c := hSel
    _ ≤ (K : ℝ) * (18 * (b : ℝ) / (Real.log (b : ℝ)) ^ 2)
          * (C * (Real.log (Real.log (b : ℝ))) ^ 3) := by
        have h_target : (0 : ℝ) ≤ K * (18 * (b : ℝ) / (Real.log (b : ℝ)) ^ 2) :=
          mul_nonneg (le_of_lt hK)
            (div_nonneg (mul_nonneg (by norm_num) (le_of_lt hbpos))
              (le_of_lt (pow_pos hlogbpos 2)))
        refine mul_le_mul ?_ hShat (Shat_nonneg a c) h_target
        rw [mul_div_assoc]
        exact mul_le_mul_of_nonneg_left hquot (le_of_lt hK)
    _ = (K * 18 * C) * (b : ℝ) * (Real.log (Real.log (b : ℝ))) ^ 3
          / (Real.log (b : ℝ)) ^ 2 := by ring

/- ## 14. Real-valued `M` composition (the factor version of the banked brick) -/

/-- Strip product with a real-valued pointwise bound `M` and a factor `g` (the real-valued
counterpart of the banked `strip_product_bound_gen`; no `Nat.ceil` is needed). -/
theorem strip_product_bound_gen_real (M : ℕ → ℝ) (C : ℝ) (g : ℕ → ℝ) (hC : 0 < C)
    (hMnn : ∀ᶠ b : ℕ in atTop, 0 ≤ M b)
    (hg0 : ∀ᶠ b : ℕ in atTop, 0 ≤ g b)
    (hshape : ∀ᶠ b : ℕ in atTop, M b ≤ C * b * g b / (Real.log b) ^ 2) :
    ∀ᶠ b : ℕ in atTop,
      ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * M b
        ≤ 60 * C * b * g b / (Real.log b) ^ ((1 : ℝ) / 6) := by
  filter_upwards [Filter.eventually_ge_atTop 3, hshape, hg0, hMnn] with b hb hMb hgb hMnb
  have hL1 : (1 : ℝ) ≤ Real.log b := one_le_log hb
  have hLpos : (0 : ℝ) < Real.log b := lt_of_lt_of_le one_pos hL1
  have hY := Ythr_succ_le hb
  have hw := wthr_two_mul_succ_le hb
  have hwnn : (0 : ℝ) ≤ 2 * (wthr b : ℝ) + 1 := by positivity
  have hBig1 : (0 : ℝ) ≤ 12 * (Real.log b) ^ ((4 : ℝ) / 3) := by positivity
  have hBig : (0 : ℝ) ≤ (12 * (Real.log b) ^ ((4 : ℝ) / 3)) * (5 * Real.sqrt (Real.log b)) :=
    mul_nonneg hBig1 (by positivity)
  have hCb : (0 : ℝ) ≤ C * b * g b / (Real.log b) ^ 2 := by positivity
  have hstep : ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) ≤
      (12 * (Real.log b) ^ ((4 : ℝ) / 3)) * (5 * Real.sqrt (Real.log b)) :=
    mul_le_mul hY hw hwnn hBig1
  have hstep2 : ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * M b ≤
      (12 * (Real.log b) ^ ((4 : ℝ) / 3)) * (5 * Real.sqrt (Real.log b)) *
        (C * b * g b / (Real.log b) ^ 2) :=
    mul_le_mul hstep hMb hMnb hBig
  refine hstep2.trans_eq ?_
  rw [Real.sqrt_eq_rpow]
  have hpow : (Real.log b) ^ ((4 : ℝ) / 3) * (Real.log b) ^ ((1 : ℝ) / 2)
      = (Real.log b) ^ ((11 : ℝ) / 6) := by
    rw [← Real.rpow_add hLpos]
    norm_num
  have hsq : (Real.log b) ^ ((11 : ℝ) / 6) / (Real.log b) ^ 2
      = ((Real.log b) ^ ((1 : ℝ) / 6))⁻¹ := by
    have hsplit : (Real.log b) ^ 2
        = (Real.log b) ^ ((11 : ℝ) / 6) * (Real.log b) ^ ((1 : ℝ) / 6) := by
      rw [← Real.rpow_add hLpos]
      norm_num
    rw [hsplit]
    have hne : (Real.log b) ^ ((11 : ℝ) / 6) ≠ 0 :=
      ne_of_gt (Real.rpow_pos_of_pos hLpos _)
    field_simp
  have key : (12 * (Real.log b) ^ ((4 : ℝ) / 3)) * (5 * (Real.log b) ^ ((1 : ℝ) / 2)) *
        (C * b * g b / (Real.log b) ^ 2)
      = 60 * C * b * g b *
          ((Real.log b) ^ ((4 : ℝ) / 3) * (Real.log b) ^ ((1 : ℝ) / 2) /
            (Real.log b) ^ 2) := by ring
  rw [key, hpow, hsq]
  ring

/-- The general sufficient shape, real-valued `M`: `M b ≤ C b g(b)/(log b)²` eventually, `g ≥ 0`
eventually and `g(b)/(log b)^(1/6) → 0` give the strip product `≤ ε b` eventually. -/
theorem strip_product_tendsto_of_shape_gen_real (M : ℕ → ℝ) (C : ℝ) (g : ℕ → ℝ) (hC : 0 < C)
    (hMnn : ∀ᶠ b : ℕ in atTop, 0 ≤ M b)
    (hg0 : ∀ᶠ b : ℕ in atTop, 0 ≤ g b)
    (hg : Tendsto (fun b : ℕ => g b / (Real.log (b : ℝ)) ^ ((1 : ℝ) / 6)) atTop (𝓝 0))
    (hshape : ∀ᶠ b : ℕ in atTop, M b ≤ C * b * g b / (Real.log b) ^ 2) :
    ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * M b ≤ ε * b := by
  intro ε hε
  have hc : 0 < 60 * C := by positivity
  have hev : ∀ᶠ b : ℕ in atTop, g b / (Real.log b) ^ ((1 : ℝ) / 6) ≤ ε / (60 * C) :=
    Filter.Tendsto.eventually_le_const (by positivity : (0 : ℝ) < ε / (60 * C)) hg
  filter_upwards [strip_product_bound_gen_real M C g hC hMnn hg0 hshape, hev] with b hb hbε
  calc ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * M b
      ≤ 60 * C * b * g b / (Real.log b) ^ ((1 : ℝ) / 6) := hb
    _ = (60 * C * (g b / (Real.log b) ^ ((1 : ℝ) / 6))) * b := by ring
    _ ≤ ε * b := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        have h' : 60 * C * (g b / (Real.log b) ^ ((1 : ℝ) / 6)) ≤ 60 * C * (ε / (60 * C)) :=
          mul_le_mul_of_nonneg_left hbε (le_of_lt hc)
        have heq : 60 * C * (ε / (60 * C)) = ε := by field_simp
        linarith

/-- **Summation transport, real `M` without ceilings.** A uniform real pointwise bound `M ≥ 0`
on the fixed-offset triple counts in the strip gives the smooth count bound
`(Y+1)(2w+1)·M` directly (this is the real-valued analogue of the copied
`triple_card_le_strip_mul`, with no `Nat.ceil` factor). -/
theorem triple_card_le_strip_mul_real' (b Y w : ℕ) (M : ℝ) (hM0 : 0 ≤ M)
    (hM : ∀ a c : ℕ, 1 ≤ a → 1 ≤ c → a ≤ Y → c ≤ Y → c ≤ a + w → a ≤ c + w →
      ((TripleSetOff b a c).card : ℝ) ≤ M) :
    ((TripleSet b Y w).card : ℝ) ≤ ((Y : ℝ) + 1) * (2 * (w : ℝ) + 1) * M := by
  classical
  have h1 : ((TripleSet b Y w).card : ℝ)
      ≤ ((offsetStrip Y w).biUnion (fun p : ℕ × ℕ => TripleSetOff b p.1 p.2)).card := by
    exact_mod_cast Finset.card_le_card (tripleSet_subset_strip_biUnion b Y w)
  have h2 : (((offsetStrip Y w).biUnion (fun p : ℕ × ℕ => TripleSetOff b p.1 p.2)).card : ℝ)
      ≤ ∑ p ∈ offsetStrip Y w, ((TripleSetOff b p.1 p.2).card : ℝ) := by
    exact_mod_cast Finset.card_biUnion_le
  have h3 : ∑ p ∈ offsetStrip Y w, ((TripleSetOff b p.1 p.2).card : ℝ)
      ≤ ∑ _p ∈ offsetStrip Y w, M := by
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨ha1, hc1, haY, hcY, hca, hac⟩ := mem_offsetStrip.mp hp
    exact hM p.1 p.2 ha1 hc1 haY hcY hca hac
  have h4 : ∑ _p ∈ offsetStrip Y w, M = ((offsetStrip Y w).card : ℝ) * M := by
    simp [Finset.sum_const, nsmul_eq_mul]
  have h5 : ((offsetStrip Y w).card : ℝ) * M
      ≤ ((Y : ℝ) + 1) * (2 * (w : ℝ) + 1) * M := by
    have hc : ((offsetStrip Y w).card : ℝ) ≤ ((Y : ℝ) + 1) * (2 * (w : ℝ) + 1) := by
      have h := strip_count Y w
      have h' : ((offsetStrip Y w).card : ℝ) ≤ (((Y + 1) * (2 * w + 1) : ℕ) : ℝ) := by
        exact_mod_cast h
      simpa using h'
    exact mul_le_mul_of_nonneg_right hc hM0
  calc ((TripleSet b Y w).card : ℝ)
      ≤ (((offsetStrip Y w).biUnion (fun p : ℕ × ℕ => TripleSetOff b p.1 p.2)).card : ℝ) := h1
    _ ≤ ∑ p ∈ offsetStrip Y w, ((TripleSetOff b p.1 p.2).card : ℝ) := h2
    _ ≤ ∑ _p ∈ offsetStrip Y w, M := h3
    _ = ((offsetStrip Y w).card : ℝ) * M := h4
    _ ≤ ((Y : ℝ) + 1) * (2 * (w : ℝ) + 1) * M := h5

/- ## 15. The bridge: pointwise Selberg at `x = p_b` + Mertens factor ⟹ `H1` -/

/-- **The bridge.** Let the uniform pointwise Selberg upper-bound sieve hold at `x = p_b` in the
`Shat` form, uniformly in the classical offset range `a, c ≤ x^(1/4)`, and let the Mertens-type
factor bound `Shat a c ≤ C (log log b)^3` hold on the strip `a, c ≤ Ythr b` for `b ≥ 10^22` (an
explicit constant `C > 0`). Then the small-near-tie density-zero statement `H1` holds.

The two inputs:
* `hSel` is the Selberg theorem in three linear forms (proved in this file as
  `prime_triples_general_upper_bound`);
* `hShat` is the Mertens-type estimate `∏_{p ≤ y}(1 + 1/p) ≪ log y` applied to the singular
  factor `Shat a c = ∏_{p | 6ac(a+c)}(1 + 3/p)`.  It is only needed on the strip, which is where
  `Shat_le_loglog_cube` supplies it unconditionally; `H1_of_selberg_only` below does exactly that. -/
theorem H1_of_pointwise_selberg (K C : ℝ) (hK : 0 < K) (hC : 0 < C)
    (hSel : ∀ (b a c : ℕ), 1 ≤ a → 1 ≤ c →
      (a : ℝ) ≤ (Nat.nth Nat.Prime b : ℝ) ^ ((1 : ℝ) / 4) →
      (c : ℝ) ≤ (Nat.nth Nat.Prime b : ℝ) ^ ((1 : ℝ) / 4) →
      ((TripleSetOff b a c).card : ℝ)
        ≤ (K : ℝ) * (Nat.nth Nat.Prime b : ℝ)
            / (Real.log (Nat.nth Nat.Prime b : ℝ)) ^ 3 * Shat a c)
    (hShat : ∀ (b a c : ℕ), 10 ^ 22 ≤ b → 1 ≤ a → 1 ≤ c → a ≤ Ythr b → c ≤ Ythr b →
      Shat a c ≤ C * (Real.log (Real.log (b : ℝ))) ^ 3) :
    H1 := by
  set g : ℕ → ℝ := fun b => (Real.log (Real.log (b : ℝ))) ^ 3 with hgdef
  have hg0 : ∀ᶠ b : ℕ in atTop, 0 ≤ g b := by
    have hloglog : Tendsto (fun b : ℕ => Real.log (Real.log (b : ℝ))) atTop atTop :=
      Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    filter_upwards [hloglog.eventually (eventually_ge_atTop (1 : ℝ))] with b hb
    exact pow_nonneg (by linarith) 3
  have hg : Tendsto (fun b : ℕ => g b / (Real.log (b : ℝ)) ^ ((1 : ℝ) / 6)) atTop (𝓝 0) :=
    tendsto_loglog_cube_div_log_rpow
  set M : ℕ → ℝ := fun b =>
    if b < 10 ^ 22 then (Nat.nth Nat.Prime b : ℝ) + 1
    else (K * 18 * C) * (b : ℝ) * g b / (Real.log (b : ℝ)) ^ 2 with hMdef
  have hM : ∀ b a c : ℕ, 1 ≤ a → 1 ≤ c → a ≤ Ythr b → c ≤ Ythr b →
      c ≤ a + wthr b → a ≤ c + wthr b → ((TripleSetOff b a c).card : ℝ) ≤ M b := by
    intro b a c ha hc haY hcY hca hac
    by_cases hb : b < 10 ^ 22
    · rw [hMdef]
      simp only [if_pos hb]
      have hsub : TripleSetOff b a c ⊆ Finset.range (Nat.nth Nat.Prime b) :=
        Finset.filter_subset _ _
      have hcard : (TripleSetOff b a c).card ≤ Nat.nth Nat.Prime b := by
        calc (TripleSetOff b a c).card ≤ (Finset.range (Nat.nth Nat.Prime b)).card :=
              Finset.card_le_card hsub
          _ = Nat.nth Nat.Prime b := Finset.card_range _
      have hcast : ((TripleSetOff b a c).card : ℝ) ≤ (Nat.nth Nat.Prime b : ℝ) := by
        exact_mod_cast hcard
      linarith
    · rw [hMdef]
      simp only [if_neg hb]
      have hb22 : 10 ^ 22 ≤ b := by omega
      have hx := Ythr_le_nth_rpow_quarter hb22
      have hax : (a : ℝ) ≤ (Nat.nth Nat.Prime b : ℝ) ^ ((1 : ℝ) / 4) :=
        le_trans (by exact_mod_cast haY) hx
      have hcx : (c : ℝ) ≤ (Nat.nth Nat.Prime b : ℝ) ^ ((1 : ℝ) / 4) :=
        le_trans (by exact_mod_cast hcY) hx
      exact offStrip_selberg_bound K C hK b a c hb22 (hSel b a c ha hc hax hcx)
        (hShat b a c hb22 ha hc haY hcY)
  have hM0 : ∀ᶠ b : ℕ in atTop, 0 ≤ M b := by
    filter_upwards [eventually_ge_atTop (10 ^ 22), hg0] with b hb hgb
    rw [hMdef]
    simp only [if_neg (by omega : ¬ b < 10 ^ 22)]
    have hb0 : (0 : ℝ) < (b : ℝ) := by
      have : 0 < b := by omega
      exact_mod_cast this
    have hgb0 : 0 ≤ g b := hgb
    have h1 : (0 : ℝ) ≤ K * 18 * C :=
      mul_nonneg (mul_nonneg hK.le (by norm_num)) hC.le
    have hb1 : (1 : ℝ) < (b : ℝ) := by
      have : 1 < b := by omega
      exact_mod_cast this
    have hL : (0 : ℝ) < Real.log (b : ℝ) := Real.log_pos hb1
    exact div_nonneg (mul_nonneg (mul_nonneg h1 hb0.le) hgb0) (pow_pos hL 2).le
  have hshape : ∀ᶠ b : ℕ in atTop,
      M b ≤ (K * 18 * C) * (b : ℝ) * g b / (Real.log (b : ℝ)) ^ 2 := by
    filter_upwards [eventually_ge_atTop (10 ^ 22)] with b hb
    rw [hMdef]
    simp only [if_neg (by omega : ¬ b < 10 ^ 22)]
    exact le_refl _
  have hprod : ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      ((Ythr b : ℝ) + 1) * (2 * (wthr b : ℝ) + 1) * M b ≤ ε * b :=
    strip_product_tendsto_of_shape_gen_real M (K * 18 * C) g
      (mul_pos (mul_pos hK (by norm_num)) hC) hM0 hg0 hg hshape
  have hSieve : ∀ ε : ℝ, 0 < ε → ∀ᶠ b : ℕ in atTop,
      ((TripleSet b (Ythr b) (wthr b)).card : ℝ) ≤ ε * b := by
    intro ε hε
    filter_upwards [hprod ε hε, hM0] with b hb hb0
    have hcard := triple_card_le_strip_mul_real' b (Ythr b) (wthr b) (M b) hb0
      (fun a c ha hc haY hcY hca hac => hM b a c ha hc haY hcY hca hac)
    exact hcard.trans hb
  exact near_tie_density_zero_of_triple_count Ythr wthr hSieve

/-- **The bridge with no Mertens-type hypothesis.**  The pointwise Selberg upper-bound sieve (the
final analytic input, discharged unconditionally in `H1_unconditional` below) implies `H1` on its
own: the factor hypothesis `hShat` of
`H1_of_pointwise_selberg` is discharged unconditionally by `Shat_le_loglog_cube`, with the
explicit constant `C = 10^6`. -/
theorem H1_of_selberg_only
    (hSel : ∀ (b a c : ℕ), 1 ≤ a → 1 ≤ c →
      (a : ℝ) ≤ (Nat.nth Nat.Prime b : ℝ) ^ ((1 : ℝ) / 4) →
      (c : ℝ) ≤ (Nat.nth Nat.Prime b : ℝ) ^ ((1 : ℝ) / 4) →
      ((TripleSetOff b a c).card : ℝ)
        ≤ (10 ^ 6 : ℝ) * (Nat.nth Nat.Prime b : ℝ)
            / (Real.log (Nat.nth Nat.Prime b : ℝ)) ^ 3 * Shat a c) :
    H1 :=
  H1_of_pointwise_selberg (10 ^ 6) (10 ^ 6) (by norm_num) (by norm_num) hSel
    (fun b a c hb ha hc haY hcY => Shat_le_loglog_cube hb ha hc haY hcY)

end OMA.Erdos218SelbergToH1


/-! ## 15. `H1` unconditionally

Assembly: `prime_triples_general_upper_bound` (general-offset Selberg, ported from
@carterleffen's AP-case argument) supplies the pointwise Selberg bound in the constant-flexible
form, and `H1_of_pointwise_selberg`
with `K = C0`, `C = 10^6` turns it into `H1`.  The only bridge is
`genSingularProduct a c <= Shat a c` (the `p > 3` product is a sub-product with factors >= 1). -/

namespace OMA.Erdos218SelbergToH1

/-- The Selberg singular product over `p > 3` is at most our `Shat` (same set, more factors, all `>= 1`). -/
theorem genSingularProduct_le_Shat (a c : ℕ) :
    OMALib.Sieve.genSingularProduct a c ≤ Shat a c := by
  have hsplit : Shat a c
      = (∏ p ∈ (OMALib.Sieve.genMod a c).primeFactors.filter (fun p => 3 < p), (1 + 3 / (p : ℝ)))
        * (∏ p ∈ (OMALib.Sieve.genMod a c).primeFactors.filter (fun p => ¬ 3 < p),
            (1 + 3 / (p : ℝ))) := by
    rw [Shat, OMALib.Sieve.genMod, Finset.prod_filter_mul_prod_filter_not]
  have hone : (1 : ℝ) ≤ ∏ p ∈ (OMALib.Sieve.genMod a c).primeFactors.filter (fun p => 3 < p),
      (1 + 3 / (p : ℝ)) :=
    Finset.one_le_prod (fun p _ => by
      have h3 : (0 : ℝ) ≤ 3 / (p : ℝ) := by positivity
      linarith)
  have hsecond : (1 : ℝ) ≤ ∏ p ∈ (OMALib.Sieve.genMod a c).primeFactors.filter (fun p => ¬ 3 < p),
      (1 + 3 / (p : ℝ)) :=
    Finset.one_le_prod (fun p _ => by
      have h3 : (0 : ℝ) ≤ 3 / (p : ℝ) := by positivity
      linarith)
  rw [hsplit, OMALib.Sieve.genSingularProduct]
  nlinarith [hone, hsecond]

/-- **`H1`, unconditionally.**  The general-offset Selberg upper bound implies the small-near-tie
density-zero statement, with no remaining hypothesis: the Selberg upper bound itself is
`OMALib.Sieve.prime_triples_general_upper_bound`, proved in this file. -/
theorem H1_unconditional : H1 := by
  obtain ⟨C0, hC0, hbound⟩ := OMALib.Sieve.prime_triples_general_upper_bound
  refine H1_of_pointwise_selberg C0 (10 ^ 6) hC0 (by norm_num) ?_ ?_
  · intro b a c ha hc hax hcx
    have hp2 : 2 ≤ Nat.nth Nat.Prime b := (Nat.prime_nth_prime b).two_le
    have hgen := hbound a c ha hc (Nat.nth Nat.Prime b) hp2
    have hsub : TripleSetOff b a c ⊆
        (Finset.range (Nat.nth Nat.Prime b + 1)).filter
          (fun p => p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime) := by
      intro p hpI
      simp only [TripleSetOff, Finset.mem_filter, Finset.mem_range] at hpI ⊢
      exact ⟨by omega, hpI.2⟩
    have hcard : ((TripleSetOff b a c).card : ℝ)
        ≤ (((Finset.range (Nat.nth Nat.Prime b + 1)).filter
          (fun p => p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime)).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    have hpR : (0 : ℝ) < (Nat.nth Nat.Prime b : ℝ) := by
      have := Nat.prime_nth_prime b
      exact_mod_cast this.pos
    have hlogp : (0 : ℝ) < Real.log (Nat.nth Nat.Prime b : ℝ) := by
      refine Real.log_pos ?_
      have := Nat.prime_nth_prime b
      exact_mod_cast this.one_lt
    have hcoef : (0 : ℝ) ≤ C0 * ((Nat.nth Nat.Prime b : ℝ)
        / Real.log (Nat.nth Nat.Prime b : ℝ) ^ 3) :=
      mul_nonneg hC0.le (div_nonneg hpR.le (pow_pos hlogp 3).le)
    refine hcard.trans ?_
    calc (((Finset.range (Nat.nth Nat.Prime b + 1)).filter
          (fun p => p.Prime ∧ (p + a).Prime ∧ (p + a + c).Prime)).card : ℝ)
        ≤ C0 * (((Nat.nth Nat.Prime b : ℝ)) / Real.log (Nat.nth Nat.Prime b : ℝ) ^ 3)
            * OMALib.Sieve.genSingularProduct a c := hgen
      _ ≤ C0 * (((Nat.nth Nat.Prime b : ℝ)) / Real.log (Nat.nth Nat.Prime b : ℝ) ^ 3)
            * Shat a c := mul_le_mul_of_nonneg_left (genSingularProduct_le_Shat a c) hcoef
      _ = C0 * (Nat.nth Nat.Prime b : ℝ) / (Real.log (Nat.nth Nat.Prime b : ℝ)) ^ 3
            * Shat a c := by ring
  · intro b a c hb ha hc haY hcY
    exact Shat_le_loglog_cube hb ha hc haY hcY

end OMA.Erdos218SelbergToH1


/-! ## 16. `R1.H2` proved: the frozen step's sieve half is now unconditional

Assembly (this submission).  `H1_unconditional` (section 15) proves the sieve half.
The frozen step `Erdos218.erdos_218.variants.le.R1.H2.R1` (namespace
`OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1`, verbatim above) has
`main_of_sieve : H1 -> R1.H2`, whose `H1` uses the *real* condition
`|d_{n+1} - d_n| <= sqrt (log b)`.  The bridge below shows that set is contained in our integer-width
`SmallNearTie`, so our `H1_unconditional` feeds `main_of_sieve`. -/

namespace OMA.Erdos218SelbergToH1

open OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1 (H1)

/-- **The frozen step's `H1` follows from our `H1`.**  On the relevant `n`, the real near-tie condition
`|d_{n+1} - d_n| <= sqrt (log b)` implies the integer width condition with `wthr b = ceil (sqrt (log b))`,
and the gap heights agree with `Ythr b`; so the frozen filter is contained in `SmallNearTie`. -/
theorem frozenH1_of_H1 (h : OMA.Erdos218SelbergToH1.H1) :
    OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1.H1 := by
  intro ε hε
  filter_upwards [h ε hε] with b hb
  have hYceil : Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) = Ythr b := rfl
  have hsub : (Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧
          primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧
          primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)))
      ⊆ SmallNearTie b (Ythr b) (wthr b) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_range] at hn
    rw [SmallNearTie, Finset.mem_filter]
    obtain ⟨hnb, hre, hY1, hY2⟩ := hn
    have habs1 : ((primeGap (n + 1) : ℝ) - (primeGap n : ℝ)) ≤ Real.sqrt (Real.log (b : ℝ)) :=
      (abs_le.mp hre).2
    have hlow : -Real.sqrt (Real.log (b : ℝ)) ≤ (primeGap (n + 1) : ℝ) - (primeGap n : ℝ) :=
      (abs_le.mp hre).1
    have habs2 : ((primeGap n : ℝ) - (primeGap (n + 1) : ℝ)) ≤ Real.sqrt (Real.log (b : ℝ)) := by
      linarith
    have hw1 : ((primeGap (n + 1) : ℝ) - (primeGap n : ℝ)) ≤ (wthr b : ℝ) :=
      le_trans habs1 (Nat.le_ceil (Real.sqrt (Real.log (b : ℝ))))
    have hw2 : ((primeGap n : ℝ) - (primeGap (n + 1) : ℝ)) ≤ (wthr b : ℝ) :=
      le_trans habs2 (Nat.le_ceil (Real.sqrt (Real.log (b : ℝ))))
    have hw1' : primeGap (n + 1) ≤ primeGap n + wthr b := by
      have hz : ((primeGap (n + 1) : ℤ) - (primeGap n : ℤ)) ≤ (wthr b : ℤ) := by
        have hc : (((primeGap (n + 1) : ℤ) - (primeGap n : ℤ) : ℤ) : ℝ) ≤ (wthr b : ℝ) := by
          push_cast
          exact hw1
        exact_mod_cast hc
      omega
    have hw2' : primeGap n ≤ primeGap (n + 1) + wthr b := by
      have hz : ((primeGap n : ℤ) - (primeGap (n + 1) : ℤ)) ≤ (wthr b : ℤ) := by
        have hc : (((primeGap n : ℤ) - (primeGap (n + 1) : ℤ) : ℤ) : ℝ) ≤ (wthr b : ℝ) := by
          push_cast
          exact hw2
        exact_mod_cast hc
      omega
    exact ⟨Finset.mem_range.mpr hnb, hYceil ▸ hY1, hYceil ▸ hY2, hw1', hw2'⟩
  have hcard : (((Finset.range b).filter (fun n =>
        (|(primeGap (n + 1) : ℝ) - primeGap n| ≤ Real.sqrt (Real.log (b : ℝ))) ∧
          primeGap n ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)) ∧
          primeGap (n + 1) ≤ Nat.ceil ((Real.log ((b : ℝ) + 2)) ^ ((4 : ℝ) / 3)))).card : ℝ)
      ≤ ((SmallNearTie b (Ythr b) (wthr b)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans hb

end OMA.Erdos218SelbergToH1

/-- **`R1.H2` proved.**  The frozen step's sieve half is `H1_unconditional`; its large-gap half
(`H2_proof`) is proved unconditionally in the same file. -/
theorem OMA.solution : OMA.R_Erdos218_erdos_218_variants_le_R1.H2 :=
  OMA.R_Erdos218_erdos_218_variants_le_R1_H2_R1.main_of_sieve
    (OMA.Erdos218SelbergToH1.frozenH1_of_H1 OMA.Erdos218SelbergToH1.H1_unconditional)
