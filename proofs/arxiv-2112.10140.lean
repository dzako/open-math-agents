import OMAStatements.S_arxiv_2112_10140
import Mathlib

/-!
# Lemma 5.4: a unique eventually-zero solution of the inhomogeneous recurrence

Let `k` be a field of characteristic `p > 0`, `A` an endomorphism of `V`, `α : k`, and
`b : ℕ → V` a sequence that vanishes past some `Nb`. Write `step A α n` for `n * α • 1 - A`
and `transition A α p` for the product of the `p` consecutive steps `step A α 0 … step A α (p-1)`.

If `transition A α p` is nilpotent, then for every `v : V` there is exactly one eventually-zero
`a : ℕ → V` with `a 0 = v` and `a (n+1) = step A α n (a n) + b n`.

The proof puts the forward orbit in closed form,
`a n = transition A α n v + ∑ j ∈ range n, prod A α (j+1) (n-(j+1)) (b j)`,
and uses that the step operators are `p`-periodic, so a window of `N * p` consecutive steps
contains `N` full periods and therefore vanishes once `transition A α p ^ N = 0`.
-/

namespace Arxiv211210140

open OMA.S_arxiv_2112_10140

variable {k V : Type*} [Field k] [AddCommGroup V] [Module k V]

/-- Product of the `k` step operators starting at index `j`, highest index on the left. -/
def prod (A : Module.End k V) (α : k) (j : ℕ) : ℕ → Module.End k V
  | 0 => 1
  | k + 1 => step A α (j + k) * prod A α j k

lemma prod_zero (A : Module.End k V) (α : k) (j : ℕ) : prod A α j 0 = 1 := rfl

lemma prod_succ (A : Module.End k V) (α : k) (j k : ℕ) :
    prod A α j (k + 1) = step A α (j + k) * prod A α j k := rfl

lemma transition_zero (A : Module.End k V) (α : k) : transition A α 0 = 1 := rfl

lemma transition_succ (A : Module.End k V) (α : k) (n : ℕ) :
    transition A α (n + 1) = step A α n * transition A α n := rfl

lemma smul_one_mul (c : k) (x : Module.End k V) :
    (c • (1 : Module.End k V)) * x = c • x := by
  rw [smul_mul_assoc, one_mul]

lemma mul_smul_one (c : k) (x : Module.End k V) :
    x * (c • (1 : Module.End k V)) = c • x := by
  rw [mul_smul_comm, mul_one]

lemma smul_one_comm (c : k) (x : Module.End k V) :
    (c • (1 : Module.End k V)) * x = x * (c • (1 : Module.End k V)) := by
  rw [smul_one_mul, mul_smul_one]

lemma sub_mul_comm {R : Type*} [Ring R] {x p q : R} (hpq : p * q = q * p) (hpx : p * x = x * p)
    (hqx : q * x = x * q) : (p - x) * (q - x) = (q - x) * (p - x) := by
  simp only [sub_mul, mul_sub, hpq, hpx, hqx]
  abel

lemma step_comm (A : Module.End k V) (α : k) (i j : ℕ) :
    step A α i * step A α j = step A α j * step A α i := by
  unfold step
  exact sub_mul_comm (smul_one_comm _ _) (smul_one_comm _ _) (smul_one_comm _ _)

lemma step_add_char (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (n : ℕ) :
    step A α (n + p) = step A α n := by
  unfold step
  rw [Nat.cast_add, CharP.cast_eq_zero k p, add_zero]

lemma step_transition_comm (A : Module.End k V) (α : k) (n m : ℕ) :
    step A α n * transition A α m = transition A α m * step A α n := by
  induction m with
  | zero => rw [transition_zero, mul_one, one_mul]
  | succ m ih =>
    calc step A α n * transition A α (m + 1)
        = step A α n * (step A α m * transition A α m) := by rw [transition_succ]
      _ = (step A α n * step A α m) * transition A α m := by rw [mul_assoc]
      _ = (step A α m * step A α n) * transition A α m := by rw [step_comm]
      _ = step A α m * (step A α n * transition A α m) := by rw [mul_assoc]
      _ = step A α m * (transition A α m * step A α n) := by rw [ih]
      _ = (step A α m * transition A α m) * step A α n := by rw [mul_assoc]
      _ = transition A α (m + 1) * step A α n := by rw [transition_succ]

lemma transition_add (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (n : ℕ) :
    transition A α (n + p) = transition A α p * transition A α n := by
  induction n with
  | zero => rw [Nat.zero_add, transition_zero, mul_one]
  | succ n ih =>
    calc transition A α (n + 1 + p)
        = step A α (n + p) * transition A α (n + p) := by rw [Nat.succ_add, transition_succ]
      _ = step A α n * (transition A α p * transition A α n) := by rw [step_add_char, ih]
      _ = (step A α n * transition A α p) * transition A α n := by rw [mul_assoc]
      _ = (transition A α p * step A α n) * transition A α n := by rw [step_transition_comm]
      _ = transition A α p * (step A α n * transition A α n) := by rw [mul_assoc]
      _ = transition A α p * transition A α (n + 1) := by rw [transition_succ]

lemma step_prod_comm (A : Module.End k V) (α : k) (n j k : ℕ) :
    step A α n * prod A α j k = prod A α j k * step A α n := by
  induction k with
  | zero => rw [prod_zero, mul_one, one_mul]
  | succ k ih =>
    calc step A α n * prod A α j (k + 1)
        = step A α n * (step A α (j + k) * prod A α j k) := by rw [prod_succ]
      _ = (step A α n * step A α (j + k)) * prod A α j k := by rw [mul_assoc]
      _ = (step A α (j + k) * step A α n) * prod A α j k := by rw [step_comm]
      _ = step A α (j + k) * (step A α n * prod A α j k) := by rw [mul_assoc]
      _ = step A α (j + k) * (prod A α j k * step A α n) := by rw [ih]
      _ = (step A α (j + k) * prod A α j k) * step A α n := by rw [mul_assoc]
      _ = prod A α j (k + 1) * step A α n := by rw [prod_succ]

lemma prod_bottom (A : Module.End k V) (α : k) (j k : ℕ) :
    prod A α j (k + 1) = prod A α (j + 1) k * step A α j := by
  induction k with
  | zero => simp only [prod_succ, prod_zero, mul_one, one_mul, Nat.add_zero]
  | succ k ih =>
    have h : (j + 1) + k = j + (k + 1) := by rw [Nat.add_right_comm, Nat.add_assoc]
    have ih' : step A α (j + k) * prod A α j k = prod A α (j + 1) k * step A α j := by
      rw [← prod_succ, ih]
    simp only [prod_succ, h, ih', mul_assoc]

lemma prod_split (A : Module.End k V) (α : k) (j k l : ℕ) :
    prod A α j (k + l) = prod A α (j + k) l * prod A α j k := by
  induction l with
  | zero => simp only [Nat.add_zero, prod_zero, one_mul]
  | succ l ih =>
    have h : k + (l + 1) = k + l + 1 := by rw [← Nat.add_assoc]
    rw [h]
    simp only [prod_succ]
    rw [ih, mul_assoc, Nat.add_assoc]

lemma prod_shift (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (j k : ℕ) :
    prod A α (j + p) k = prod A α j k := by
  induction k with
  | zero => rw [prod_zero, prod_zero]
  | succ k ih =>
    rw [prod_succ, prod_succ, Nat.add_right_comm j p k, step_add_char, ih]

lemma prod_shift_mul (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (j k m : ℕ) :
    prod A α (j + m * p) k = prod A α j k := by
  induction m with
  | zero => rw [Nat.zero_mul, Nat.add_zero]
  | succ m ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, prod_shift, ih]

lemma prod_full_start (A : Module.End k V) (α : k) (p : ℕ) :
    prod A α 0 p = transition A α p := by
  induction p with
  | zero => rw [prod_zero, transition_zero]
  | succ p ih => rw [prod_succ, Nat.zero_add, transition_succ, ih]

lemma prod_slide (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (hp : 0 < p) (j : ℕ) :
    prod A α j p = prod A α (j + 1) p := by
  have hp' : p - 1 + 1 = p := Nat.sub_add_cancel hp
  have h2 : (j + 1) + (p - 1) = j + p := by
    rw [Nat.add_right_comm, Nat.add_assoc, hp']
  calc prod A α j p
      = prod A α j (p - 1 + 1) := by rw [hp']
    _ = prod A α (j + 1) (p - 1) * step A α j := by rw [prod_bottom]
    _ = step A α j * prod A α (j + 1) (p - 1) := by rw [step_prod_comm]
    _ = step A α (j + p) * prod A α (j + 1) (p - 1) := by rw [← step_add_char]
    _ = step A α ((j + 1) + (p - 1)) * prod A α (j + 1) (p - 1) := by rw [h2]
    _ = prod A α (j + 1) (p - 1 + 1) := by rw [prod_succ]
    _ = prod A α (j + 1) p := by rw [hp']

lemma prod_full (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (hp : 0 < p) (j : ℕ) :
    prod A α j p = transition A α p := by
  have key : ∀ i : ℕ, prod A α i p = prod A α 0 p := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => rw [← prod_slide A α p hp i, ih]
  rw [key j, prod_full_start]

lemma prod_period_pow (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (hp : 0 < p) (j q : ℕ) :
    prod A α j (q * p) = transition A α p ^ q := by
  induction q with
  | zero => rw [Nat.zero_mul, prod_zero, pow_zero]
  | succ q ih =>
    rw [Nat.succ_mul, prod_split, prod_full A α p hp, ih, pow_succ']

lemma prod_eq_zero (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (hp : 0 < p) {N : ℕ}
    (hN : transition A α p ^ N = 0) (j L : ℕ) (hL : N * p ≤ L) : prod A α j L = 0 := by
  have hsplit : N * p + (L - N * p) = L := Nat.add_sub_of_le hL
  rw [← hsplit, prod_split, prod_period_pow A α p hp, hN, mul_zero]

/-- The forward orbit of the inhomogeneous recurrence. -/
def orbit (A : Module.End k V) (α : k) (b : ℕ → V) (v : V) : ℕ → V
  | 0 => v
  | n + 1 => step A α n (orbit A α b v n) + b n

/-- The `j`-th summand in the closed form of the orbit at time `n`. -/
def term (A : Module.End k V) (α : k) (b : ℕ → V) (n j : ℕ) : V :=
  prod A α (j + 1) (n - (j + 1)) (b j)

lemma term_succ (A : Module.End k V) (α : k) (b : ℕ → V) {n j : ℕ} (h : j < n) :
    term A α b (n + 1) j = step A α n (term A α b n j) := by
  have hle : j + 1 ≤ n := Nat.succ_le_of_lt h
  have hpos : 0 < n - j := Nat.sub_pos_of_lt h
  have h2a : n + 1 - (j + 1) = n - j := Nat.succ_sub_succ n j
  have h2b : n - (j + 1) + 1 = n - j := by
    rw [Nat.sub_succ]
    exact Nat.succ_pred_eq_of_pos hpos
  have h2 : n + 1 - (j + 1) = n - (j + 1) + 1 := by rw [h2a, h2b]
  have h3 : j + 1 + (n - (j + 1)) = n := Nat.add_sub_of_le hle
  unfold term
  rw [h2, prod_succ, h3]
  simp only [Module.End.mul_eq_comp, LinearMap.comp_apply]

lemma orbit_eq (A : Module.End k V) (α : k) (b : ℕ → V) (v : V) (n : ℕ) :
    orbit A α b v n = transition A α n v + ∑ j ∈ Finset.range n, term A α b n j := by
  induction n with
  | zero => simp [orbit, term, transition_zero]
  | succ n ih =>
    have hcongr : ∀ j ∈ Finset.range n, term A α b (n + 1) j = step A α n (term A α b n j) :=
      fun j hj => term_succ A α b (Finset.mem_range.mp hj)
    have hlast : term A α b (n + 1) n = b n := by
      unfold term
      rw [Nat.succ_sub_succ, Nat.sub_self, prod_zero]
      rfl
    rw [orbit, ih, map_add, map_sum, Finset.sum_range_succ,
      Finset.sum_congr rfl hcongr, hlast, transition_succ]
    simp only [Module.End.mul_eq_comp, LinearMap.comp_apply]
    abel

lemma transition_add_mul (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (m q : ℕ) :
    transition A α (m + q * p) = transition A α p ^ q * transition A α m := by
  induction q with
  | zero => rw [Nat.zero_mul, Nat.add_zero, pow_zero, one_mul]
  | succ q ih =>
    rw [Nat.succ_mul, ← Nat.add_assoc, transition_add, ih, pow_succ', mul_assoc]

lemma transition_eq_zero (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] {N : ℕ}
    (hN : transition A α p ^ N = 0) {n : ℕ} (hn : N * p ≤ n) : transition A α n = 0 := by
  have h : n - N * p + N * p = n := Nat.sub_add_cancel hn
  rw [← h, transition_add_mul, hN, zero_mul]

lemma orbit_vanishes (A : Module.End k V) (α : k) (p : ℕ) [CharP k p] (hp : 0 < p) {N : ℕ}
    (hN : transition A α p ^ N = 0) {Nb : ℕ} {b : ℕ → V} (hb : ∀ n ≥ Nb, b n = 0) (v : V) :
    ∀ n ≥ Nb + N * p, orbit A α b v n = 0 := by
  intro n hn
  have hT : transition A α n v = 0 := by
    rw [transition_eq_zero A α p hN (n := n) (Nat.le_trans (Nat.le_add_left (N * p) Nb) hn),
      LinearMap.zero_apply]
  have hS : ∑ j ∈ Finset.range n, term A α b n j = 0 := by
    apply Finset.sum_eq_zero
    intro j hj
    have hjlt : j < n := Finset.mem_range.mp hj
    by_cases hjn : j < Nb
    · have h1 : j + 1 ≤ Nb := hjn
      have hle : j + 1 ≤ n := Nat.succ_le_of_lt hjlt
      have hn' : j + 1 + N * p ≤ n := Nat.le_trans (Nat.add_le_add_right h1 (N * p)) hn
      have hlen : N * p ≤ n - (j + 1) := by
        refine Nat.le_sub_of_add_le ?_
        rw [Nat.add_comm]
        exact hn'
      rw [term, prod_eq_zero A α p hp hN (j + 1) (n - (j + 1)) hlen]
      simp
    · rw [term, hb j (Nat.le_of_not_lt hjn)]
      simp
  rw [orbit_eq, hT, hS, zero_add]


/-- Uniqueness of the inhomogeneous recurrence, for fixed initial value. -/
lemma unique_solution (A : Module.End k V) (α : k) (b : ℕ → V) (a a' : ℕ → V)
    (h0 : a 0 = a' 0)
    (ha : ∀ n, a (n + 1) = step A α n (a n) + b n)
    (ha' : ∀ n, a' (n + 1) = step A α n (a' n) + b n) : a = a' := by
  funext n
  induction n with
  | zero => exact h0
  | succ n ih => rw [ha n, ha' n, ih]

end Arxiv211210140

open Arxiv211210140 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2112_10140.main := by
  intro k V _ _ _ p _ hp A α hnil b hb v
  obtain ⟨N, hN⟩ := hnil
  obtain ⟨Nb, hb'⟩ := hb
  refine ⟨orbit A α b v, ⟨⟨Nb + N * p, orbit_vanishes A α p hp hN hb' v⟩, rfl, fun n => rfl⟩, ?_⟩
  rintro a haP
  obtain ⟨-, ha0, ha⟩ := haP
  exact unique_solution A α b a (orbit A α b v) ha0 ha (fun n => rfl)
