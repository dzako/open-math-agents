import OMAStatements.S_mo_157736
import Mathlib

/-!
# Proof of MO 157736

We prove all claims of `OMA.S_mo_157736.main` on `M k t`, the expected maximum of `k` independent
length-`t` Rademacher random walks:
1. Exact two-walk formula `M 2 t = t * centralBinom t / 4^t`: via `max a b = (a + b)/2 + |a - b|/2`,
   splitting `(Fin t → Bool) × (Fin t → Bool) ≃ (Fin (t + t) → Bool)` and telescoping binomial sums.
2. Superadditivity `M k s + M l t ≤ M (k * l) (s + t)`: via integer tail-sum representation and
   two applications of finite Jensen (`Finset.pow_sum_le_card_mul_sum_pow`) to show stochastic
   dominance `P(max_i X_i + max_j Y_j ≤ u) ≥ P(X + Y ≤ u)^(k * l)`.
3. Upper bound `M k t ≤ min t (sqrt (2 * t * log k))`: Massart's finite lemma from `cosh x ≤ exp(x^2/2)`.
4. Lower bound: elementary splitting into `log k > 2 * t` (all-true walk tail bound) and
   `log k ≤ 2 * t` (balanced block superadditivity from `M 2 m` and `M 3 1`).
-/

namespace OMA.P_mo_157736

open OMA.S_mo_157736 OMA.S_mo_157736.RademacherRounds Finset Real

private def scoreZ {t : ℕ} (w : Fin t → Bool) : ℤ := ∑ i : Fin t, if w i then 1 else -1

private lemma score_eq_scoreZ {t : ℕ} (w : Fin t → Bool) : score w = (scoreZ w : ℝ) := by
  simp [score, scoreZ]

private lemma scoreZ_bounds {t : ℕ} (w : Fin t → Bool) :
    -(t : ℤ) ≤ scoreZ w ∧ scoreZ w ≤ t := by
  have h1 : ∀ i : Fin t, (-1 : ℤ) ≤ if w i then 1 else -1 := fun i => by
    cases w i <;> norm_num
  have h2 : ∀ i : Fin t, (if w i then (1 : ℤ) else -1) ≤ 1 := fun i => by
    cases w i <;> norm_num
  constructor
  · calc
      -(t : ℤ) = ∑ _ : Fin t, (-1 : ℤ) := by simp
      _ ≤ ∑ i : Fin t, if w i then (1 : ℤ) else -1 := Finset.sum_le_sum fun i _ => h1 i
  · calc
      ∑ i : Fin t, (if w i then (1 : ℤ) else -1) ≤ ∑ _ : Fin t, (1 : ℤ) :=
          Finset.sum_le_sum fun i _ => h2 i
      _ = t := by simp

private lemma succ_mul_choose_eq' (n k : ℕ) :
    (n + 1) * Nat.choose n k = (k + 1) * Nat.choose (n + 1) (k + 1) := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k => simp [Nat.choose_succ_succ]
  | succ n ih =>
    cases k with
    | zero => simp [Nat.choose_one_right]
    | succ k =>
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      simp only [Nat.succ_eq_add_one]
      have h1 := ih k
      have h2 := ih (k + 1)
      have hpas : Nat.choose (n + 1) (k + 1) = Nat.choose n k + Nat.choose n (k + 1) := by
        simpa [Nat.succ_eq_add_one] using Nat.choose_succ_succ n k
      calc
        (n + 1 + 1) * Nat.choose (n + 1) (k + 1)
            = (n + 1) * Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1) := by ring
        _ = (n + 1) * (Nat.choose n k + Nat.choose n (k + 1)) + Nat.choose (n + 1) (k + 1) := by
              rw [hpas]
        _ = (n + 1) * Nat.choose n k + (n + 1) * Nat.choose n (k + 1) + Nat.choose (n + 1) (k + 1) := by
              ring
        _ = (k + 1) * Nat.choose (n + 1) (k + 1) + (k + 1 + 1) * Nat.choose (n + 1) (k + 1 + 1) +
              Nat.choose (n + 1) (k + 1) := by
              rw [h1, h2]
        _ = (k + 1 + 1) * (Nat.choose (n + 1) (k + 1) + Nat.choose (n + 1) (k + 1 + 1)) := by ring

private lemma sum_range_sub_rev (g : ℕ → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, (g i - g (i + 1)) = g 0 - g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma score_not {t : ℕ} (w : Fin t → Bool) :
    score (fun i => !(w i)) = -score w := by
  simp only [score, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases h : w i = true
  · simp [h]
  · have hf : w i = false := Bool.eq_false_iff.mpr h
    simp [hf]

private lemma sum_score_eq_zero (t : ℕ) :
    ∑ w : Fin t → Bool, score w = 0 := by
  let e : (Fin t → Bool) ≃ (Fin t → Bool) :=
    { toFun := fun w i => !(w i)
      invFun := fun w i => !(w i)
      left_inv := fun w => by ext i; simp
      right_inv := fun w => by ext i; simp }
  have h1 : ∑ w : Fin t → Bool, score (e w) = ∑ w : Fin t → Bool, score w :=
    Fintype.sum_equiv e (fun w => score (e w)) score (fun _ => rfl)
  have h2 : ∑ w : Fin t → Bool, score (e w) = - ∑ w : Fin t → Bool, score w := by
    have hs : ∀ w : Fin t → Bool, score (e w) = -score w := fun w => score_not w
    simp only [hs, Finset.sum_neg_distrib]
  linarith

private lemma best_eq_sup {k : ℕ} (hk : 0 < k) (f : Fin k → ℝ) :
    best f = Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ f := by
  unfold best
  exact dif_pos ⟨⟨0, hk⟩, Finset.mem_univ _⟩

private lemma M_one_left (t : ℕ) : M 1 t = 0 := by
  unfold M avg best
  let e : (Fin 1 → Fin t → Bool) ≃ (Fin t → Bool) :=
    { toFun := fun a => a 0
      invFun := fun w _ => w
      left_inv := fun a => by ext i j; fin_cases i; rfl
      right_inv := fun _ => rfl }
  have hsum : ∑ a : Fin 1 → Fin t → Bool,
      (if h : (Finset.univ : Finset (Fin 1)).Nonempty then
        Finset.univ.sup' h (fun i => score (a i)) else 0) =
      ∑ w : Fin t → Bool, score w := by
    refine Fintype.sum_equiv e _ score fun a => ?_
    rw [dif_pos Finset.univ_nonempty]
    refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
    · fin_cases i; exact le_rfl
    · exact Finset.le_sup' (fun i => score (a i)) (Finset.mem_univ 0)
  rw [hsum, sum_score_eq_zero, zero_div]

private lemma M_zero_right (k : ℕ) (hk : 0 < k) : M k 0 = 0 := by
  unfold M avg
  have hne : (Finset.univ : Finset (Fin k)).Nonempty :=
    ⟨⟨0, hk⟩, Finset.mem_univ _⟩
  have hzero : ∀ a : Fin k → Fin 0 → Bool, best (fun i => score (a i)) = 0 := by
    intro a
    rw [best_eq_sup hk]
    have hscore : ∀ i : Fin k, score (a i) = 0 := fun i => by simp [score]
    simp_rw [hscore]
    exact Finset.sup'_const hne 0
  simp [hzero]

private lemma M_le_self (k t : ℕ) (hk : 0 < k) : M k t ≤ t := by
  unfold M avg
  have hcard : (0 : ℝ) < Fintype.card (Fin k → Fin t → Bool) := by positivity
  rw [div_le_iff₀ hcard]
  calc
    ∑ a : Fin k → Fin t → Bool, best (fun i => score (a i))
        ≤ ∑ _ : Fin k → Fin t → Bool, (t : ℝ) := by
          refine Finset.sum_le_sum fun a _ => ?_
          rw [best_eq_sup hk]
          refine Finset.sup'_le _ _ fun i _ => ?_
          rw [score_eq_scoreZ]
          exact_mod_cast (scoreZ_bounds (a i)).2
    _ = (Fintype.card (Fin k → Fin t → Bool) : ℝ) * t := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ = (t : ℝ) * Fintype.card (Fin k → Fin t → Bool) := by ring

private lemma M_mono_left {k₁ k₂ : ℕ} (hk1 : 0 < k₁) (h12 : k₁ ≤ k₂) (t : ℕ) :
    M k₁ t ≤ M k₂ t := by
  have hk2 : 0 < k₂ := lt_of_lt_of_le hk1 h12
  let m := k₂ - k₁
  have hm : k₁ + m = k₂ := Nat.add_sub_cancel' h12
  let e : ((Fin k₁ → Fin t → Bool) × (Fin m → Fin t → Bool)) ≃ (Fin k₂ → Fin t → Bool) :=
    { toFun := fun p i =>
        if hi : i.val < k₁ then p.1 ⟨i.val, hi⟩ else p.2 ⟨i.val - k₁, by omega⟩
      invFun := fun a =>
        (fun i => a ⟨i.val, lt_of_lt_of_le i.isLt h12⟩,
         fun j => a ⟨k₁ + j.val, by omega⟩)
      left_inv := fun p => by
        ext i j
        · dsimp; rw [dif_pos i.isLt]
        · dsimp
          have hnot : ¬ (k₁ + i.val < k₁) := by omega
          rw [dif_neg hnot]
          exact congrArg (fun x => p.2 x j) (Fin.ext (Nat.add_sub_cancel_left k₁ i.val))
      right_inv := fun a => by
        ext i j
        dsimp
        split_ifs with hi
        · rfl
        · congr 1; exact Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hi)) }
  have hbest_le : ∀ p : (Fin k₁ → Fin t → Bool) × (Fin m → Fin t → Bool),
      best (fun i => score (p.1 i)) ≤ best (fun i => score (e p i)) := by
    intro p
    rw [best_eq_sup hk1, best_eq_sup hk2]
    refine Finset.sup'_le _ _ fun i _ => ?_
    let i' : Fin k₂ := ⟨i.val, lt_of_lt_of_le i.isLt h12⟩
    have heq : score (e p i') = score (p.1 i) := by
      dsimp [e, i']
      rw [dif_pos i.isLt]
    rw [← heq]
    exact Finset.le_sup' (fun j => score (e p j)) (Finset.mem_univ i')
  have hsum_le :
      (Fintype.card (Fin m → Fin t → Bool) : ℝ) *
        ∑ a₁ : Fin k₁ → Fin t → Bool, best (fun i => score (a₁ i)) ≤
        ∑ a₂ : Fin k₂ → Fin t → Bool, best (fun i => score (a₂ i)) := by
    have h1 :
        ∑ p : (Fin k₁ → Fin t → Bool) × (Fin m → Fin t → Bool), best (fun i => score (p.1 i)) =
          (Fintype.card (Fin m → Fin t → Bool) : ℝ) *
            ∑ a₁ : Fin k₁ → Fin t → Bool, best (fun i => score (a₁ i)) := by
      rw [Fintype.sum_prod_type_right]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h2 :
        ∑ p : (Fin k₁ → Fin t → Bool) × (Fin m → Fin t → Bool), best (fun i => score (e p i)) =
          ∑ a₂ : Fin k₂ → Fin t → Bool, best (fun i => score (a₂ i)) :=
      Fintype.sum_equiv e (fun p => best (fun i => score (e p i)))
        (fun a₂ => best (fun i => score (a₂ i))) (fun _ => rfl)
    rw [← h1, ← h2]
    exact Finset.sum_le_sum fun p _ => hbest_le p
  unfold M avg
  have hcard1_pos : (0 : ℝ) < Fintype.card (Fin k₁ → Fin t → Bool) := by positivity
  have hcard2_pos : (0 : ℝ) < Fintype.card (Fin k₂ → Fin t → Bool) := by positivity
  have hcard_eq : (Fintype.card (Fin k₂ → Fin t → Bool) : ℝ) =
      (Fintype.card (Fin k₁ → Fin t → Bool) : ℝ) *
        (Fintype.card (Fin m → Fin t → Bool) : ℝ) := by
    have hc := (Fintype.card_congr e).symm
    rw [Fintype.card_prod] at hc
    exact_mod_cast hc
  rw [div_le_div_iff₀ hcard1_pos hcard2_pos, hcard_eq]
  calc
    (∑ a₁ : Fin k₁ → Fin t → Bool, best (fun i => score (a₁ i))) *
        ((Fintype.card (Fin k₁ → Fin t → Bool) : ℝ) *
          (Fintype.card (Fin m → Fin t → Bool) : ℝ))
        = ((Fintype.card (Fin m → Fin t → Bool) : ℝ) *
            ∑ a₁ : Fin k₁ → Fin t → Bool, best (fun i => score (a₁ i))) *
            (Fintype.card (Fin k₁ → Fin t → Bool) : ℝ) := by ring
    _ ≤ (∑ a₂ : Fin k₂ → Fin t → Bool, best (fun i => score (a₂ i))) *
          (Fintype.card (Fin k₁ → Fin t → Bool) : ℝ) :=
        mul_le_mul_of_nonneg_right hsum_le hcard1_pos.le

private lemma M_one_right (k : ℕ) (hk : 0 < k) :
    M k 1 = 1 - 2 / (2 : ℝ) ^ k := by
  unfold M avg
  let e : (Fin k → Fin 1 → Bool) ≃ (Fin k → Bool) :=
    { toFun := fun a i => a i 0
      invFun := fun b i _ => b i
      left_inv := fun a => by ext i j; fin_cases j; rfl
      right_inv := fun _ => rfl }
  have hsum :
      ∑ a : Fin k → Fin 1 → Bool, best (fun i => score (a i)) =
        ∑ b : Fin k → Bool, if (∀ i, b i = false) then (-1 : ℝ) else 1 := by
    refine Fintype.sum_equiv e _ _ fun a => ?_
    rw [best_eq_sup hk]
    have hscore : ∀ i : Fin k, score (a i) = if e a i then 1 else -1 := fun i => by
      simp [score, e]
    simp_rw [hscore]
    by_cases hall : ∀ i, e a i = false
    · rw [if_pos hall]
      have hc : ∀ i : Fin k, (if e a i then (1 : ℝ) else -1) = -1 := fun i => by simp [hall i]
      simp_rw [hc]
      exact Finset.sup'_const ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (-1)
    · rw [if_neg hall]
      push Not at hall
      rcases hall with ⟨i₀, hi₀⟩
      have htrue : e a i₀ = true := Bool.eq_true_of_not_eq_false hi₀
      refine le_antisymm ?_ ?_
      · refine Finset.sup'_le _ _ fun i _ => ?_
        cases e a i <;> norm_num
      · calc
          (1 : ℝ) = if e a i₀ then 1 else -1 := by simp [htrue]
          _ ≤ Finset.univ.sup' _ (fun i => if e a i then (1 : ℝ) else -1) :=
              Finset.le_sup' (fun i => if e a i then (1 : ℝ) else -1) (Finset.mem_univ i₀)
  have hsingle : (∑ b : Fin k → Bool, if (∀ i, b i = false) then (-1 : ℝ) else 1) =
      (2 : ℝ) ^ k - 2 := by
    let bf : Fin k → Bool := fun _ => false
    have hrewrite :
        ∑ b : Fin k → Bool, (if (∀ i, b i = false) then (-1 : ℝ) else 1) =
          ∑ b : Fin k → Bool, (1 + if b = bf then (-2 : ℝ) else 0) := by
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases hb : b = bf
      · subst hb; simp [bf]; norm_num
      · have hnot : ¬ ∀ i, b i = false := fun h => hb (funext h)
        simp [hnot, hb]
    rw [hrewrite, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
      Fintype.card_bool, Fintype.card_fin, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
      Finset.sum_ite_eq', if_pos (Finset.mem_univ bf)]
    ring
  have hcard : (Fintype.card (Fin k → Fin 1 → Bool) : ℝ) = (2 : ℝ) ^ k := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hsum, hsingle, hcard, sub_div, div_self (by positivity)]

private lemma sum_abs_score_even (t : ℕ) :
    ∑ z : Fin (t + t) → Bool, |score z| = 2 * (t : ℝ) * (Nat.centralBinom t : ℝ) := by
  by_cases ht0 : t = 0
  · subst ht0
    simp [Nat.centralBinom, score]
  have htpos : 0 < t := Nat.pos_of_ne_zero ht0
  let e : (Fin (t + t) → Bool) ≃ Finset (Fin (t + t)) :=
    { toFun := fun z => Finset.univ.filter fun j => z j
      invFun := fun s j => decide (j ∈ s)
      left_inv := fun z => by ext j; simp
      right_inv := fun s => by ext j; simp }
  have hscore_card : ∀ z : Fin (t + t) → Bool,
      score z = 2 * ((e z).card : ℝ) - (2 * t : ℝ) := by
    intro z
    have hsplit : score z =
        (∑ i ∈ e z, (1 : ℝ)) + ∑ i ∈ (e z)ᶜ, (-1 : ℝ) := by
      unfold score
      rw [← Finset.sum_add_sum_compl (e z)]
      congr 1
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hzi : z i = true := (Finset.mem_filter.mp hi).2
        simp [hzi]
      · refine Finset.sum_congr rfl fun i hi => ?_
        have hzi : z i = false := by
          have := Finset.mem_compl.mp hi
          simp [e] at this
          exact this
        simp [hzi]
    rw [hsplit, Finset.sum_const, Finset.sum_const, nsmul_eq_mul, nsmul_eq_mul, mul_one, mul_neg_one,
      Finset.card_compl, Fintype.card_fin]
    have hle : (e z).card ≤ t + t := by
      simpa using Finset.card_le_univ (e z)
    rw [Nat.cast_sub hle, Nat.cast_add]
    ring
  have hsum_set :
      ∑ z : Fin (t + t) → Bool, |score z| =
        ∑ s : Finset (Fin (t + t)), |(2 : ℝ) * (s.card : ℝ) - (2 * t : ℝ)| := by
    refine Fintype.sum_equiv e _ _ fun z => by rw [hscore_card z]
  rw [hsum_set]
  have hfib :
      ∑ s : Finset (Fin (t + t)), |(2 : ℝ) * (s.card : ℝ) - (2 * t : ℝ)| =
        ∑ m ∈ Finset.range (2 * t + 1),
          (Nat.choose (2 * t) m : ℝ) * |(2 : ℝ) * (m : ℝ) - (2 * t : ℝ)| := by
    have hmaps : ∀ s ∈ (Finset.univ : Finset (Finset (Fin (t + t)))),
        s.card ∈ Finset.range (2 * t + 1) := by
      intro s _
      rw [Finset.mem_range]
      have hle := Finset.card_le_univ s
      rw [Fintype.card_fin] at hle
      omega
    rw [← Finset.sum_fiberwise_of_maps_to hmaps]
    refine Finset.sum_congr rfl fun m _ => ?_
    have hcong :
        ∑ s ∈ Finset.univ.filter (fun s : Finset (Fin (t + t)) => s.card = m),
          |(2 : ℝ) * (s.card : ℝ) - (2 * t : ℝ)| =
        ∑ _ ∈ Finset.univ.filter (fun s : Finset (Fin (t + t)) => s.card = m),
          |(2 : ℝ) * (m : ℝ) - (2 * t : ℝ)| := by
      refine Finset.sum_congr rfl fun s hs => ?_
      rw [(Finset.mem_filter.mp hs).2]
    rw [hcong, Finset.sum_const, nsmul_eq_mul]
    have hcard_pow :
        (Finset.univ.filter (fun s : Finset (Fin (t + t)) => s.card = m)).card =
          Nat.choose (2 * t) m := by
      have heq : Finset.univ.filter (fun s : Finset (Fin (t + t)) => s.card = m) =
          Finset.powersetCard m (Finset.univ : Finset (Fin (t + t))) := by
        ext s; simp [Finset.mem_powersetCard]
      rw [heq, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
      congr 1
      omega
    rw [hcard_pow]
  rw [hfib]
  have hsplit_range :
      ∑ m ∈ Finset.range (2 * t + 1),
        (Nat.choose (2 * t) m : ℝ) * |(2 : ℝ) * (m : ℝ) - (2 * t : ℝ)| =
        (∑ m ∈ Finset.range t, (Nat.choose (2 * t) m : ℝ) * ((2 * t : ℝ) - 2 * m)) +
        0 +
        (∑ m ∈ Finset.Ico (t + 1) (2 * t + 1), (Nat.choose (2 * t) m : ℝ) * (2 * m - 2 * t)) := by
    have hr1 : Finset.range (2 * t + 1) = Finset.range (t + 1) ∪ Finset.Ico (t + 1) (2 * t + 1) := by
      ext m; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (t + 1)) (Finset.Ico (t + 1) (2 * t + 1)) := by
      rw [Finset.disjoint_left]
      intro m hm1 hm2
      simp only [Finset.mem_range, Finset.mem_Ico] at hm1 hm2
      omega
    rw [hr1, Finset.sum_union hdisj, Finset.sum_range_succ]
    have hmid : (Nat.choose (2 * t) t : ℝ) * |(2 : ℝ) * (t : ℝ) - (2 * t : ℝ)| = 0 := by simp
    rw [hmid]
    congr 1
    · congr 1
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_range] at hm
      have hneg : (2 : ℝ) * (m : ℝ) - (2 * t : ℝ) ≤ 0 := by
        have hm' : (m : ℝ) < t := by exact_mod_cast hm
        linarith
      rw [abs_of_nonpos hneg]
      ring
    · refine Finset.sum_congr rfl fun m hm => ?_
      rw [Finset.mem_Ico] at hm
      have hpos : 0 ≤ (2 : ℝ) * (m : ℝ) - (2 * t : ℝ) := by
        have hm' : (t : ℝ) + 1 ≤ m := by exact_mod_cast hm.1
        linarith
      rw [abs_of_nonneg hpos]
  have hsymm :
      ∑ m ∈ Finset.range t, (Nat.choose (2 * t) m : ℝ) * ((2 * t : ℝ) - 2 * m) =
        ∑ m ∈ Finset.Ico (t + 1) (2 * t + 1), (Nat.choose (2 * t) m : ℝ) * (2 * m - 2 * t) := by
    refine Finset.sum_bij (fun m _ => 2 * t - m) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_range] at hm
      rw [Finset.mem_Ico]
      omega
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      omega
    · intro m hm
      rw [Finset.mem_Ico] at hm
      refine ⟨2 * t - m, Finset.mem_range.mpr (by omega), by omega⟩
    · intro m hm
      rw [Finset.mem_range] at hm
      have hch : Nat.choose (2 * t) (2 * t - m) = Nat.choose (2 * t) m :=
        Nat.choose_symm (by omega)
      rw [hch, Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat]
      ring
  have htele :
      ∑ m ∈ Finset.Ico (t + 1) (2 * t + 1), (Nat.choose (2 * t) m : ℝ) * (2 * m - 2 * t) =
        (t : ℝ) * (Nat.centralBinom t : ℝ) := by
    have hterm : ∀ m ∈ Finset.Ico (t + 1) (2 * t + 1),
        (Nat.choose (2 * t) m : ℝ) * (2 * m - 2 * t) =
          (2 * t : ℝ) * ((Nat.choose (2 * t - 1) (m - 1) : ℝ) - (Nat.choose (2 * t - 1) m : ℝ)) := by
      intro m hm
      rw [Finset.mem_Ico] at hm
      have hm1 : 1 ≤ m := by omega
      have h2t1 : 1 ≤ 2 * t := by omega
      have hnat1 : m * Nat.choose (2 * t) m = 2 * t * Nat.choose (2 * t - 1) (m - 1) := by
        have h := succ_mul_choose_eq' (2 * t - 1) (m - 1)
        rw [Nat.sub_add_cancel h2t1, Nat.sub_add_cancel hm1] at h
        exact h.symm
      have hnat2 : Nat.choose (2 * t) m = Nat.choose (2 * t - 1) (m - 1) + Nat.choose (2 * t - 1) m := by
        have h := Nat.choose_succ_succ (2 * t - 1) (m - 1)
        simp only [Nat.succ_eq_add_one, Nat.sub_add_cancel h2t1, Nat.sub_add_cancel hm1] at h
        exact h
      have hr1 : (m : ℝ) * (Nat.choose (2 * t) m : ℝ) = (2 * t : ℝ) * (Nat.choose (2 * t - 1) (m - 1) : ℝ) := by
        exact_mod_cast hnat1
      have hr2 : (Nat.choose (2 * t) m : ℝ) =
          (Nat.choose (2 * t - 1) (m - 1) : ℝ) + (Nat.choose (2 * t - 1) m : ℝ) := by
        exact_mod_cast hnat2
      calc
        (Nat.choose (2 * t) m : ℝ) * (2 * m - 2 * t)
            = 2 * ((m : ℝ) * (Nat.choose (2 * t) m : ℝ)) - (2 * t : ℝ) * (Nat.choose (2 * t) m : ℝ) := by ring
        _ = 2 * ((2 * t : ℝ) * (Nat.choose (2 * t - 1) (m - 1) : ℝ)) -
              (2 * t : ℝ) * ((Nat.choose (2 * t - 1) (m - 1) : ℝ) + (Nat.choose (2 * t - 1) m : ℝ)) := by
              rw [hr1, hr2]
        _ = (2 * t : ℝ) * ((Nat.choose (2 * t - 1) (m - 1) : ℝ) - (Nat.choose (2 * t - 1) m : ℝ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    have hshift :
        ∑ m ∈ Finset.Ico (t + 1) (2 * t + 1),
          ((Nat.choose (2 * t - 1) (m - 1) : ℝ) - (Nat.choose (2 * t - 1) m : ℝ)) =
          ∑ i ∈ Finset.range t,
            ((Nat.choose (2 * t - 1) (t + i) : ℝ) - (Nat.choose (2 * t - 1) (t + (i + 1)) : ℝ)) := by
      refine Finset.sum_bij (fun m _ => m - (t + 1)) ?_ ?_ ?_ ?_
      · intro m hm; rw [Finset.mem_Ico] at hm; rw [Finset.mem_range]; omega
      · intro a ha b hb hab; rw [Finset.mem_Ico] at ha hb; omega
      · intro i hi; rw [Finset.mem_range] at hi
        exact ⟨t + 1 + i, Finset.mem_Ico.mpr (by omega), by omega⟩
      · intro m hm
        rw [Finset.mem_Ico] at hm
        exact congrArg₂ (fun a b => (Nat.choose (2 * t - 1) a : ℝ) - (Nat.choose (2 * t - 1) b : ℝ))
          (by omega) (by omega)
    rw [hshift, sum_range_sub_rev (fun i => (Nat.choose (2 * t - 1) (t + i) : ℝ)) t,
      Nat.add_zero, show t + t = 2 * t by omega]
    have hzero : Nat.choose (2 * t - 1) (2 * t) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [hzero, Nat.cast_zero, sub_zero]
    have hcb : 2 * Nat.choose (2 * t - 1) t = Nat.centralBinom t := by
      have h1 : 2 * t * Nat.choose (2 * t - 1) t = t * Nat.centralBinom t := by
        have h2 := succ_mul_choose_eq' (2 * t - 1) (t - 1)
        have h3 : t * Nat.choose (2 * t) t = 2 * t * Nat.choose (2 * t - 1) (t - 1) := by
          rw [Nat.sub_add_cancel (by omega : 1 ≤ 2 * t), Nat.sub_add_cancel htpos] at h2
          exact h2.symm
        have h4 : Nat.choose (2 * t - 1) (t - 1) = Nat.choose (2 * t - 1) t := by
          have := Nat.choose_symm (n := 2 * t - 1) (k := t) (by omega)
          rw [show 2 * t - 1 - t = t - 1 by omega] at this
          exact this
        rw [h4] at h3
        change t * Nat.centralBinom t = 2 * t * Nat.choose (2 * t - 1) t at h3
        exact h3.symm
      exact Nat.eq_of_mul_eq_mul_left htpos (by linarith)
    have hcb_r : (2 : ℝ) * (Nat.choose (2 * t - 1) t : ℝ) = (Nat.centralBinom t : ℝ) := by
      exact_mod_cast hcb
    nlinarith
  rw [hsplit_range, hsymm, add_zero, htele]
  ring

private lemma M_two (t : ℕ) : M 2 t = (t : ℝ) * (Nat.centralBinom t : ℝ) / 4 ^ t := by
  unfold M avg
  let e1 : (Fin 2 → Fin t → Bool) ≃ (Fin t → Bool) × (Fin t → Bool) :=
    { toFun := fun a => (a 0, a 1)
      invFun := fun p i => if i = 0 then p.1 else p.2
      left_inv := fun a => by ext i j; fin_cases i <;> rfl
      right_inv := fun _ => rfl }
  have hmax : ∀ a : Fin 2 → Fin t → Bool,
      best (fun i => score (a i)) =
        (score (a 0) + score (a 1)) / 2 + |score (a 0) - score (a 1)| / 2 := by
    intro a
    rw [best_eq_sup (by decide : 0 < 2)]
    have hsup : (Finset.univ.sup' ⟨⟨0, by decide⟩, Finset.mem_univ _⟩ fun i : Fin 2 => score (a i)) =
        max (score (a 0)) (score (a 1)) := by
      refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_)
        (max_le (Finset.le_sup' (fun i : Fin 2 => score (a i)) (Finset.mem_univ 0))
          (Finset.le_sup' (fun i : Fin 2 => score (a i)) (Finset.mem_univ 1)))
      fin_cases i <;> simp
    rw [hsup, max_def]
    split_ifs with hle
    · rw [abs_of_nonpos (sub_nonpos.mpr hle)]
      ring
    · rw [abs_of_pos (sub_pos.mpr (lt_of_not_ge hle))]
      ring
  have hsum_pair :
      ∑ a : Fin 2 → Fin t → Bool, best (fun i => score (a i)) =
        (∑ p : (Fin t → Bool) × (Fin t → Bool), (score p.1 + score p.2) / 2) +
        (∑ p : (Fin t → Bool) × (Fin t → Bool), |score p.1 - score p.2| / 2) := by
    rw [← Finset.sum_add_distrib]
    refine Fintype.sum_equiv e1 (fun a => best (fun i => score (a i)))
      (fun p => (score p.1 + score p.2) / 2 + |score p.1 - score p.2| / 2) fun a => ?_
    exact hmax a
  have hlin0 : ∑ p : (Fin t → Bool) × (Fin t → Bool), (score p.1 + score p.2) / 2 = 0 := by
    rw [Fintype.sum_prod_type]
    have hsplit : ∀ x : Fin t → Bool,
        ∑ y : Fin t → Bool, (score x + score y) / 2 =
          (Fintype.card (Fin t → Bool) : ℝ) * (score x / 2) + (∑ y : Fin t → Bool, score y) / 2 := by
      intro x
      simp_rw [add_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
        ← Finset.sum_div]
    simp_rw [hsplit, sum_score_eq_zero, zero_div, add_zero, ← Finset.mul_sum, ← Finset.sum_div,
      sum_score_eq_zero, zero_div, mul_zero]
  let e2 : ((Fin t → Bool) × (Fin t → Bool)) ≃ (Fin (t + t) → Bool) :=
    { toFun := fun p j => if hj : j.val < t then p.1 ⟨j.val, hj⟩ else !(p.2 ⟨j.val - t, by omega⟩)
      invFun := fun z =>
        (fun j => z ⟨j.val, by omega⟩, fun j => !(z ⟨t + j.val, by omega⟩))
      left_inv := fun p => by
        ext j
        · simp [j.isLt]
        · have hnot : ¬ (t + j.val < t) := by omega
          simp [hnot]
      right_inv := fun z => by
        ext j
        dsimp
        split_ifs with hj
        · rfl
        · simp only [Bool.not_not]; congr 1
          exact Fin.ext (Nat.add_sub_cancel' (Nat.le_of_not_lt hj)) }
  have hscore_sub : ∀ p : (Fin t → Bool) × (Fin t → Bool),
      score p.1 - score p.2 = score (e2 p) := by
    intro p
    have hsplit :
        score (e2 p) =
          (∑ j : Fin t, if (e2 p ⟨j.val, by omega⟩) then (1 : ℝ) else -1) +
          (∑ j : Fin t, if (e2 p ⟨t + j.val, by omega⟩) then (1 : ℝ) else -1) := by
      unfold score
      let eadd : Fin t ⊕ Fin t ≃ Fin (t + t) := finSumFinEquiv
      have hL : ∀ j : Fin t, eadd (Sum.inl j) = ⟨j.val, by omega⟩ := fun _ => Fin.ext rfl
      have hR : ∀ j : Fin t, eadd (Sum.inr j) = ⟨t + j.val, by omega⟩ := fun _ => Fin.ext rfl
      rw [← Fintype.sum_equiv eadd (fun s => if e2 p (eadd s) then (1 : ℝ) else -1)
        (fun j => if e2 p j then (1 : ℝ) else -1) (fun _ => rfl)]
      rw [Fintype.sum_sum_type]
      refine congrArg₂ (· + ·)
        (Finset.sum_congr rfl fun j _ => by rw [hL])
        (Finset.sum_congr rfl fun j _ => by rw [hR])
    have he2_l : ∀ j : Fin t, e2 p ⟨j.val, by omega⟩ = p.1 j := fun j =>
      dif_pos j.isLt
    have he2_r : ∀ j : Fin t, e2 p ⟨t + j.val, by omega⟩ = !(p.2 j) := by
      intro j
      have hnot : ¬ (t + j.val < t) := by omega
      have hidx : (⟨t + j.val - t, by omega⟩ : Fin t) = j :=
        Fin.ext (Nat.add_sub_cancel_left t j.val)
      change (if hj : t + j.val < t then p.1 ⟨t + j.val, hj⟩
        else !(p.2 ⟨t + j.val - t, by omega⟩)) = !(p.2 j)
      rw [dif_neg hnot, hidx]
    have hleft :
        (∑ j : Fin t, if (e2 p ⟨j.val, by omega⟩) then (1 : ℝ) else -1) = score p.1 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [he2_l j]
    have hright :
        (∑ j : Fin t, if (e2 p ⟨t + j.val, by omega⟩) then (1 : ℝ) else -1) = -score p.2 := by
      have hterm : ∀ j : Fin t,
          (if (e2 p ⟨t + j.val, by omega⟩) then (1 : ℝ) else -1) = -(if p.2 j then 1 else -1) := by
        intro j
        rw [he2_r j]
        cases p.2 j <;> norm_num
      rw [Finset.sum_congr rfl fun j _ => hterm j, Finset.sum_neg_distrib]
      rfl
    rw [hsplit, hleft, hright, sub_eq_add_neg]
  have habs_sum :
      ∑ p : (Fin t → Bool) × (Fin t → Bool), |score p.1 - score p.2| / 2 =
        (∑ z : Fin (t + t) → Bool, |score z|) / 2 := by
    rw [← Finset.sum_div]
    congr 1
    exact Fintype.sum_equiv e2 (fun p => |score p.1 - score p.2|) (fun z => |score z|)
      fun p => by rw [hscore_sub p]
  have hcard : (Fintype.card (Fin 2 → Fin t → Bool) : ℝ) = 4 ^ t := by
    simp [Fintype.card_pi, Fintype.card_bool]
    rw [← pow_mul, mul_comm, pow_mul]
    norm_num
  rw [hsum_pair, hlin0, zero_add, habs_sum, sum_abs_score_even t, hcard]
  ring

private lemma avg_int_tail_eq {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (N : ℕ) (f : Ω → ℤ) (hf : ∀ w, -(N : ℤ) ≤ f w ∧ f w ≤ N) :
    (∑ w : Ω, (f w : ℝ)) / (Fintype.card Ω : ℝ) =
      -(N : ℝ) + ∑ u ∈ Finset.Ico (-(N : ℤ)) N,
        (1 - (∑ w : Ω, if f w ≤ u then (1 : ℝ) else 0) / (Fintype.card Ω : ℝ)) := by
  have hpt : ∀ w : Ω, (f w : ℝ) =
      -(N : ℝ) + ∑ u ∈ Finset.Ico (-(N : ℤ)) N, (1 - if f w ≤ u then (1 : ℝ) else 0) := by
    intro w
    have hbw := hf w
    have hterm : ∀ u : ℤ, (1 - if f w ≤ u then (1 : ℝ) else 0) = if u < f w then 1 else 0 := by
      intro u
      split_ifs with h1 h2
      · omega
      · norm_num
      · norm_num
      · omega
    simp_rw [hterm]
    have hsplit : Finset.Ico (-(N : ℤ)) N =
        Finset.Ico (-(N : ℤ)) (f w) ∪ Finset.Ico (f w) N := by
      ext u; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.Ico (-(N : ℤ)) (f w)) (Finset.Ico (f w) N) := by
      rw [Finset.disjoint_left]
      intro u hu1 hu2
      simp only [Finset.mem_Ico] at hu1 hu2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hs1 : ∑ u ∈ Finset.Ico (-(N : ℤ)) (f w), (if u < f w then (1 : ℝ) else 0) =
        ((f w - -(N : ℤ) : ℤ).toNat : ℝ) := by
      have hcongr : ∑ u ∈ Finset.Ico (-(N : ℤ)) (f w), (if u < f w then (1 : ℝ) else 0) =
          ∑ _ ∈ Finset.Ico (-(N : ℤ)) (f w), (1 : ℝ) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [if_pos (Finset.mem_Ico.mp hu).2]
      rw [hcongr, Finset.sum_const, Int.card_Ico, nsmul_eq_mul, mul_one]
    have hs2 : ∑ u ∈ Finset.Ico (f w) N, (if u < f w then (1 : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      have := (Finset.mem_Ico.mp hu).1
      rw [if_neg (by omega)]
    rw [hs1, hs2, add_zero]
    have hnonneg : 0 ≤ f w - -(N : ℤ) := by omega
    have hcast : ((f w - -(N : ℤ) : ℤ).toNat : ℝ) = ((f w - -(N : ℤ) : ℤ) : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnonneg
    rw [hcast]
    push_cast
    ring
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := by positivity
  simp_rw [hpt]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, add_div,
    mul_div_cancel_left₀ _ hcard_pos.ne']
  congr 1
  rw [Finset.sum_comm, Finset.sum_div]
  refine Finset.sum_congr rfl fun u _ => ?_
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one,
    sub_div, div_self hcard_pos.ne']

private noncomputable def bestZ {k t : ℕ} (hk : 0 < k) (a : Fin k → Fin t → Bool) : ℤ :=
  Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => scoreZ (a i))

private lemma best_eq_cast_bestZ {k t : ℕ} (hk : 0 < k) (a : Fin k → Fin t → Bool) :
    best (fun i => score (a i)) = (bestZ hk a : ℝ) := by
  rw [best_eq_sup hk]
  dsimp [bestZ]
  refine le_antisymm (Finset.sup'_le _ _ fun i _ => ?_) ?_
  · rw [score_eq_scoreZ]
    exact_mod_cast Finset.le_sup' (fun j => scoreZ (a j)) (Finset.mem_univ i)
  · rcases Finset.exists_mem_eq_sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => scoreZ (a i)) with
      ⟨i₀, _, hi₀⟩
    rw [hi₀, ← score_eq_scoreZ]
    exact Finset.le_sup' (fun i => score (a i)) (Finset.mem_univ i₀)

private lemma bestZ_bounds {k t : ℕ} (hk : 0 < k) (a : Fin k → Fin t → Bool) :
    -(t : ℤ) ≤ bestZ hk a ∧ bestZ hk a ≤ t := by
  dsimp [bestZ]
  constructor
  · exact le_trans (scoreZ_bounds (a ⟨0, hk⟩)).1
      (Finset.le_sup' (fun i => scoreZ (a i)) (Finset.mem_univ ⟨0, hk⟩))
  · exact Finset.sup'_le _ _ fun i _ => (scoreZ_bounds (a i)).2

private lemma jensen_div_pow {Ω : Type*} [Fintype Ω] [Nonempty Ω]
    (f : Ω → ℝ) (hf : ∀ w, 0 ≤ f w) {n : ℕ} (hn : 0 < n) :
    ((∑ w : Ω, f w) / (Fintype.card Ω : ℝ)) ^ n ≤
      (∑ w : Ω, f w ^ n) / (Fintype.card Ω : ℝ) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  set N : ℝ := (Fintype.card Ω : ℝ)
  have hN : 0 < N := by positivity
  set μ : ℝ := (∑ w : Ω, f w) / N
  have hμ : 0 ≤ μ := div_nonneg (Finset.sum_nonneg fun w _ => hf w) hN.le
  have hyoung : ∀ k : ℕ, ∀ x : ℝ, 0 ≤ x →
      ((k + 1 : ℕ) : ℝ) * μ ^ k * x ≤ (k : ℝ) * μ ^ (k + 1) + x ^ (k + 1) := by
    intro k x hx
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have hsign : 0 ≤ (x ^ (k + 1) - μ ^ (k + 1)) * (x - μ) := by
        by_cases hle : μ ≤ x
        · exact mul_nonneg (sub_nonneg.mpr (pow_le_pow_left₀ hμ hle (k + 1))) (sub_nonneg.mpr hle)
        · have hle' : x ≤ μ := le_of_not_ge hle
          exact mul_nonneg_of_nonpos_of_nonpos
            (sub_nonpos.mpr (pow_le_pow_left₀ hx hle' (k + 1))) (sub_nonpos.mpr hle')
      have hμ_ih := mul_le_mul_of_nonneg_left ih hμ
      have hid1 : ((k + 1 + 1 : ℕ) : ℝ) * μ ^ (k + 1) * x =
          μ * (((k + 1 : ℕ) : ℝ) * μ ^ k * x) + μ ^ (k + 1) * x := by
        push_cast; ring
      have hid2 : ((k + 1 : ℕ) : ℝ) * μ ^ (k + 1 + 1) + x ^ (k + 1 + 1) =
          μ * ((k : ℝ) * μ ^ (k + 1) + x ^ (k + 1)) +
            (x ^ (k + 1) - μ ^ (k + 1)) * (x - μ) + μ ^ (k + 1) * x := by
        push_cast; ring
      linarith
  have hsum_young := Finset.sum_le_sum fun w (_ : w ∈ (Finset.univ : Finset Ω)) =>
    hyoung m (f w) (hf w)
  have hsum_f : ∑ w : Ω, f w = N * μ := by
    dsimp [μ]
    field_simp [hN.ne']
  rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    hsum_f] at hsum_young
  have hL : ((m + 1 : ℕ) : ℝ) * μ ^ m * (N * μ) =
      N * ((m : ℝ) * μ ^ (m + 1) + μ ^ (m + 1)) := by
    push_cast; ring
  have hR_le : N * μ ^ (m + 1) ≤ ∑ w : Ω, f w ^ (m + 1) := by
    have hNcast : (Fintype.card Ω : ℝ) = N := rfl
    rw [hNcast] at hsum_young
    linarith [hsum_young, hL]
  exact (le_div_iff₀ hN).mpr (by rw [mul_comm]; exact hR_le)

private lemma superadditive (k l s t : ℕ) (hk : 0 < k) (hl : 0 < l) :
    M k s + M l t ≤ M (k * l) (s + t) := by
  have hkl : 0 < k * l := Nat.mul_pos hk hl
  let Ωk := Fin k → Fin s → Bool
  let Ωl := Fin l → Fin t → Bool
  let Ωkl := Fin (k * l) → Fin (s + t) → Bool
  have : Nonempty Ωk := ⟨fun _ _ => false⟩
  have : Nonempty Ωl := ⟨fun _ _ => false⟩
  have : Nonempty Ωkl := ⟨fun _ _ => false⟩
  let joint : Ωk × Ωl → ℤ := fun p => bestZ hk p.1 + bestZ hl p.2
  have hjoint_bounds : ∀ p : Ωk × Ωl, -((s + t : ℕ) : ℤ) ≤ joint p ∧ joint p ≤ (s + t : ℕ) := by
    intro p
    have b1 := bestZ_bounds hk p.1
    have b2 := bestZ_bounds hl p.2
    dsimp [joint]
    omega
  have hMkl_eq : M (k * l) (s + t) =
      -((s + t : ℕ) : ℝ) + ∑ u ∈ Finset.Ico (-((s + t : ℕ) : ℤ)) (s + t : ℕ),
        (1 - (∑ a : Ωkl, if bestZ hkl a ≤ u then (1 : ℝ) else 0) / (Fintype.card Ωkl : ℝ)) := by
    have h1 := avg_int_tail_eq (s + t) (bestZ hkl) (bestZ_bounds hkl)
    unfold M avg
    simp_rw [best_eq_cast_bestZ hkl]
    exact h1
  have hsum_eq : M k s + M l t =
      -((s + t : ℕ) : ℝ) + ∑ u ∈ Finset.Ico (-((s + t : ℕ) : ℤ)) (s + t : ℕ),
        (1 - (∑ p : Ωk × Ωl, if joint p ≤ u then (1 : ℝ) else 0) / (Fintype.card (Ωk × Ωl) : ℝ)) := by
    have htail := avg_int_tail_eq (s + t) joint hjoint_bounds
    rw [← htail]
    have havg_add :
        (∑ p : Ωk × Ωl, (joint p : ℝ)) / (Fintype.card (Ωk × Ωl) : ℝ) = M k s + M l t := by
      have hcard_prod : (Fintype.card (Ωk × Ωl) : ℝ) = (Fintype.card Ωk : ℝ) * (Fintype.card Ωl : ℝ) := by
        simp [Fintype.card_prod]
      have hsum_prod :
          ∑ p : Ωk × Ωl, (joint p : ℝ) =
            (Fintype.card Ωl : ℝ) * ∑ x : Ωk, (bestZ hk x : ℝ) +
            (Fintype.card Ωk : ℝ) * ∑ y : Ωl, (bestZ hl y : ℝ) := by
        rw [Fintype.sum_prod_type]
        have hstep : ∀ x : Ωk, ∑ y : Ωl, (joint (x, y) : ℝ) =
            (Fintype.card Ωl : ℝ) * (bestZ hk x : ℝ) + ∑ y : Ωl, (bestZ hl y : ℝ) := by
          intro x
          simp only [joint, Int.cast_add, Finset.sum_add_distrib, Finset.sum_const,
            Finset.card_univ, nsmul_eq_mul]
        simp_rw [hstep, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul]
      have hk_pos : (Fintype.card Ωk : ℝ) ≠ 0 := by positivity
      have hl_pos : (Fintype.card Ωl : ℝ) ≠ 0 := by positivity
      rw [hsum_prod, hcard_prod, add_div]
      unfold M avg
      simp_rw [best_eq_cast_bestZ hk, best_eq_cast_bestZ hl]
      dsimp [Ωk, Ωl]
      field_simp [hk_pos, hl_pos]
    exact havg_add.symm
  rw [hMkl_eq, hsum_eq]
  refine add_le_add (le_refl _) (Finset.sum_le_sum fun u _ => sub_le_sub_left ?_ 1)
  have hcdf :
      (∑ a : Ωkl, if bestZ hkl a ≤ u then (1 : ℝ) else 0) / (Fintype.card Ωkl : ℝ) ≤
        (∑ p : Ωk × Ωl, if joint p ≤ u then (1 : ℝ) else 0) / (Fintype.card (Ωk × Ωl) : ℝ) := by
    let ind : (Fin s → Bool) → (Fin t → Bool) → ℝ := fun ws wt =>
      if scoreZ ws + scoreZ wt ≤ u then 1 else 0
    have hind_nonneg : ∀ ws wt, 0 ≤ ind ws wt := fun ws wt => by
      dsimp [ind]; split_ifs <;> norm_num
    let cs : ℝ := Fintype.card (Fin s → Bool)
    let ct : ℝ := Fintype.card (Fin t → Bool)
    have hcs_pos : 0 < cs := by positivity
    have hct_pos : 0 < ct := by positivity
    have hsplit_st : ∀ w : Fin (s + t) → Bool,
        scoreZ w = scoreZ (fun j : Fin s => w (finSumFinEquiv (Sum.inl j))) +
          scoreZ (fun j : Fin t => w (finSumFinEquiv (Sum.inr j))) := by
      intro w
      unfold scoreZ
      rw [← Fintype.sum_equiv finSumFinEquiv
        (fun x => if w (finSumFinEquiv x) then (1 : ℤ) else -1)
        (fun i => if w i then (1 : ℤ) else -1) (fun _ => rfl)]
      rw [Fintype.sum_sum_type]
    let e_st : (Fin (s + t) → Bool) ≃ (Fin s → Bool) × (Fin t → Bool) :=
      { toFun := fun w =>
          (fun j => w (finSumFinEquiv (Sum.inl j)), fun j => w (finSumFinEquiv (Sum.inr j)))
        invFun := fun p i => match finSumFinEquiv.symm i with
          | Sum.inl j => p.1 j
          | Sum.inr j => p.2 j
        left_inv := fun w => by
          ext i
          dsimp
          rcases h : finSumFinEquiv.symm i with j | j <;>
            · have := congrArg finSumFinEquiv h
              simp at this
              simp [this]
        right_inv := fun p => by ext j <;> simp }
    have hsingle :
        (∑ w : Fin (s + t) → Bool, if scoreZ w ≤ u then (1 : ℝ) else 0) / (cs * ct) =
          (∑ ws : Fin s → Bool, (∑ wt : Fin t → Bool, ind ws wt) / ct) / cs := by
      have h1 :
          (∑ w : Fin (s + t) → Bool, if scoreZ w ≤ u then (1 : ℝ) else 0) =
            ∑ ws : Fin s → Bool, ∑ wt : Fin t → Bool, ind ws wt := by
        calc
          ∑ w : Fin (s + t) → Bool, (if scoreZ w ≤ u then (1 : ℝ) else 0)
              = ∑ p : (Fin s → Bool) × (Fin t → Bool), ind p.1 p.2 :=
                  Fintype.sum_equiv e_st _ _ fun w => by
                    have h1w : (e_st w).1 = (fun j => w (finSumFinEquiv (Sum.inl j))) := rfl
                    have h2w : (e_st w).2 = (fun j => w (finSumFinEquiv (Sum.inr j))) := rfl
                    dsimp only [ind]
                    rw [h1w, h2w, hsplit_st w]
          _ = ∑ ws : Fin s → Bool, ∑ wt : Fin t → Bool, ind ws wt :=
                  Fintype.sum_prod_type _
      rw [h1]
      simp_rw [← Finset.sum_div]
      rw [div_div, mul_comm ct cs]
    have hLHS :
        (∑ a : Ωkl, if bestZ hkl a ≤ u then (1 : ℝ) else 0) / (Fintype.card Ωkl : ℝ) =
          ((∑ ws : Fin s → Bool, (∑ wt : Fin t → Bool, ind ws wt) / ct) / cs) ^ (k * l) := by
      have hind_best : ∀ a : Ωkl,
          (if bestZ hkl a ≤ u then (1 : ℝ) else 0) =
            ∏ i : Fin (k * l), (if scoreZ (a i) ≤ u then (1 : ℝ) else 0) := by
        intro a
        by_cases hle : bestZ hkl a ≤ u
        · rw [if_pos hle]
          symm
          refine Finset.prod_eq_one fun i _ => ?_
          have hi : scoreZ (a i) ≤ u :=
            le_trans (Finset.le_sup' (fun j => scoreZ (a j)) (Finset.mem_univ i)) hle
          rw [if_pos hi]
        · rw [if_neg hle]
          have hex : ∃ i : Fin (k * l), ¬ scoreZ (a i) ≤ u := by
            by_contra hall
            push Not at hall
            exact hle (Finset.sup'_le _ _ fun i _ => hall i)
          rcases hex with ⟨i₀, hi₀⟩
          symm
          exact Finset.prod_eq_zero (Finset.mem_univ i₀) (if_neg hi₀)
      simp_rw [hind_best]
      have hprod_sum :
          ∑ a : Ωkl, ∏ i : Fin (k * l), (if scoreZ (a i) ≤ u then (1 : ℝ) else 0) =
            (∑ w : Fin (s + t) → Bool, if scoreZ w ≤ u then (1 : ℝ) else 0) ^ (k * l) := by
        have hps := (Fintype.prod_sum (fun (_ : Fin (k * l)) (w : Fin (s + t) → Bool) =>
          if scoreZ w ≤ u then (1 : ℝ) else 0)).symm
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hps
        exact hps
      have hcard_kl : (Fintype.card Ωkl : ℝ) = (cs * ct) ^ (k * l) := by
        have hst : (Fintype.card (Fin (s + t) → Bool) : ℝ) = cs * ct := by
          simp [cs, ct, Fintype.card_pi, Fintype.card_bool, pow_add]
        simp [Ωkl, Fintype.card_pi]
        rw [← hst]
        simp [Fintype.card_pi, Fintype.card_bool]
      rw [hprod_sum, hcard_kl, ← div_pow, hsingle]
    have hind_joint : ∀ p : Ωk × Ωl,
        (if joint p ≤ u then (1 : ℝ) else 0) =
          ∏ i : Fin k, ∏ j : Fin l, ind (p.1 i) (p.2 j) := by
      intro p
      by_cases hle : joint p ≤ u
      · rw [if_pos hle]
        symm
        refine Finset.prod_eq_one fun i _ => Finset.prod_eq_one fun j _ => ?_
        have h1 : scoreZ (p.1 i) ≤ bestZ hk p.1 :=
          Finset.le_sup' (fun i' => scoreZ (p.1 i')) (Finset.mem_univ i)
        have h2 : scoreZ (p.2 j) ≤ bestZ hl p.2 :=
          Finset.le_sup' (fun j' => scoreZ (p.2 j')) (Finset.mem_univ j)
        have hsum : scoreZ (p.1 i) + scoreZ (p.2 j) ≤ u := by dsimp [joint] at hle; omega
        dsimp [ind]; rw [if_pos hsum]
      · rw [if_neg hle]
        have hex : ∃ i : Fin k, ∃ j : Fin l, ¬ (scoreZ (p.1 i) + scoreZ (p.2 j) ≤ u) := by
          by_contra hall
          push Not at hall
          apply hle
          dsimp [joint]
          have hsup1 : Finset.univ.sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => scoreZ (p.1 i)) ≤
              u - Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ (fun j => scoreZ (p.2 j)) := by
            refine Finset.sup'_le _ _ fun i _ => ?_
            have hsup2 : Finset.univ.sup' ⟨⟨0, hl⟩, Finset.mem_univ _⟩ (fun j => scoreZ (p.2 j)) ≤
                u - scoreZ (p.1 i) := by
              refine Finset.sup'_le _ _ fun j _ => ?_
              have := hall i j
              omega
            omega
          change Finset.univ.sup' _ (fun i => scoreZ (p.1 i)) +
            Finset.univ.sup' _ (fun j => scoreZ (p.2 j)) ≤ u
          omega
        rcases hex with ⟨i₀, j₀, hij⟩
        symm
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        dsimp [ind]; rw [if_neg hij]
    have hRHS :
        (∑ p : Ωk × Ωl, if joint p ≤ u then (1 : ℝ) else 0) / (Fintype.card (Ωk × Ωl) : ℝ) =
          (∑ y : Ωl, ((∑ ws : Fin s → Bool, ∏ j : Fin l, ind ws (y j)) / cs) ^ k) /
            (Fintype.card Ωl : ℝ) := by
      have hcard_prod : (Fintype.card (Ωk × Ωl) : ℝ) = cs ^ k * (Fintype.card Ωl : ℝ) := by
        have hck : (Fintype.card Ωk : ℝ) = cs ^ k := by
          simp [Ωk, cs, Fintype.card_pi]
        rw [Fintype.card_prod, Nat.cast_mul, hck]
      have hsum_swap :
          ∑ p : Ωk × Ωl, (if joint p ≤ u then (1 : ℝ) else 0) =
            ∑ y : Ωl, (∑ ws : Fin s → Bool, ∏ j : Fin l, ind ws (y j)) ^ k := by
        rw [Fintype.sum_prod_type_right]
        refine Finset.sum_congr rfl fun y _ => ?_
        simp_rw [hind_joint]
        have hps := (Fintype.prod_sum (fun (_ : Fin k) (ws : Fin s → Bool) =>
          ∏ j : Fin l, ind ws (y j))).symm
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hps
        exact hps
      rw [hsum_swap, hcard_prod]
      simp_rw [div_pow]
      rw [← Finset.sum_div, div_div]
    have hstep1 :
        ((∑ y : Ωl, (∑ ws : Fin s → Bool, ∏ j : Fin l, ind ws (y j)) / cs) /
          (Fintype.card Ωl : ℝ)) ^ k ≤
          (∑ y : Ωl, ((∑ ws : Fin s → Bool, ∏ j : Fin l, ind ws (y j)) / cs) ^ k) /
            (Fintype.card Ωl : ℝ) := by
      refine jensen_div_pow _ (fun y => ?_) hk
      exact div_nonneg (Finset.sum_nonneg fun ws _ => Finset.prod_nonneg fun j _ => hind_nonneg ws (y j))
        hcs_pos.le
    have hswap_inner :
        (∑ y : Ωl, (∑ ws : Fin s → Bool, ∏ j : Fin l, ind ws (y j)) / cs) /
          (Fintype.card Ωl : ℝ) =
          (∑ ws : Fin s → Bool, ((∑ wt : Fin t → Bool, ind ws wt) / ct) ^ l) / cs := by
      have hcard_l : (Fintype.card Ωl : ℝ) = ct ^ l := by
        simp [Ωl, ct, Fintype.card_pi]
      rw [← Finset.sum_div, Finset.sum_comm, hcard_l]
      have hws : ∀ ws : Fin s → Bool,
          ∑ y : Ωl, ∏ j : Fin l, ind ws (y j) = (∑ wt : Fin t → Bool, ind ws wt) ^ l := by
        intro ws
        have hps := (Fintype.prod_sum (fun (_ : Fin l) (wt : Fin t → Bool) => ind ws wt)).symm
        rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at hps
        exact hps
      simp_rw [hws, div_pow, ← Finset.sum_div]
      rw [div_div, div_div, mul_comm cs (ct ^ l)]
    have hstep2 :
        ((∑ ws : Fin s → Bool, (∑ wt : Fin t → Bool, ind ws wt) / ct) / cs) ^ l ≤
          (∑ ws : Fin s → Bool, ((∑ wt : Fin t → Bool, ind ws wt) / ct) ^ l) / cs := by
      have h := jensen_div_pow (fun ws : Fin s → Bool => (∑ wt : Fin t → Bool, ind ws wt) / ct)
        (fun ws => div_nonneg (Finset.sum_nonneg fun wt _ => hind_nonneg ws wt) hct_pos.le) hl
      simpa [cs] using h
    rw [hLHS, hRHS]
    calc
      ((∑ ws, (∑ wt, ind ws wt) / ct) / cs) ^ (k * l)
          = (((∑ ws, (∑ wt, ind ws wt) / ct) / cs) ^ l) ^ k := by rw [mul_comm, pow_mul]
      _ ≤ ((∑ ws, ((∑ wt, ind ws wt) / ct) ^ l) / cs) ^ k :=
            pow_le_pow_left₀ (by positivity) hstep2 k
      _ = ((∑ y : Ωl, (∑ ws, ∏ j, ind ws (y j)) / cs) / (Fintype.card Ωl : ℝ)) ^ k := by
            rw [hswap_inner]
      _ ≤ (∑ y : Ωl, ((∑ ws, ∏ j, ind ws (y j)) / cs) ^ k) / (Fintype.card Ωl : ℝ) := hstep1
  exact hcdf

private lemma M_mul_superadd {k l s t : ℕ} (hk : 0 < k) (hl : 0 < l) :
    M k s + M l t ≤ M (k * l) (s + t) :=
  superadditive k l s t hk hl

private lemma M_pow_superadd (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) :
    (a : ℝ) * M b c ≤ M (b ^ a) (a * c) := by
  induction a with
  | zero => exact False.elim (Nat.lt_irrefl 0 ha)
  | succ a ih =>
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hapos : 0 < a := Nat.pos_of_ne_zero ha0
      have hbpow : 0 < b ^ a := pow_pos hb a
      have ih' := ih hapos
      have hsup := superadditive (b ^ a) b (a * c) c hbpow hb
      have heq1 : (b ^ a) * b = b ^ (a + 1) := (pow_succ b a).symm
      have heq2 : a * c + c = (a + 1) * c := by ring
      rw [heq1, heq2] at hsup
      push_cast
      linarith

private lemma cosh_le_exp_sq_div_two (x : ℝ) (hx : 0 ≤ x) :
    Real.cosh x ≤ Real.exp (x ^ 2 / 2) := by
  let f1 : ℝ → ℝ := fun u => u * Real.cosh u - Real.sinh u
  have hf1_deriv : ∀ u : ℝ, HasDerivAt f1 (u * Real.sinh u) u := by
    intro u
    have hmul := (hasDerivAt_id' u).mul (Real.hasDerivAt_cosh u)
    have hsub := hmul.sub (Real.hasDerivAt_sinh u)
    have hder : 1 * Real.cosh u + u * Real.sinh u - Real.cosh u = u * Real.sinh u := by ring
    rwa [hder] at hsub
  have hf1_mono : MonotoneOn f1 (Set.Ici 0) := by
    refine monotoneOn_of_deriv_nonneg (convex_Ici 0) ?_ ?_ ?_
    · exact (continuous_id.mul Real.continuous_cosh).sub Real.continuous_sinh |>.continuousOn
    · exact fun u _ => (hf1_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hf1_deriv u).deriv]
      exact mul_nonneg hu0 (Real.sinh_nonneg_iff.mpr hu0)
  have hf1_nonneg : ∀ u : ℝ, 0 ≤ u → 0 ≤ f1 u := by
    intro u hu
    have h0 : f1 0 = 0 := by simp [f1]
    rw [← h0]
    exact hf1_mono (by norm_num : (0 : ℝ) ∈ Set.Ici 0) hu hu
  let f2 : ℝ → ℝ := fun u => Real.exp (-(u ^ 2 / 2)) * Real.cosh u
  have hf2_deriv : ∀ u : ℝ,
      HasDerivAt f2 (Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u)) u := by
    intro u
    have hexp_arg : HasDerivAt (fun v : ℝ => -(v ^ 2 / 2)) (-u) u := by
      have hsq : HasDerivAt (fun v : ℝ => v ^ 2) (2 * u) u := by
        simpa using hasDerivAt_pow 2 u
      have hdiv : HasDerivAt (fun v : ℝ => -(v ^ 2 / 2)) (-(2 * u / 2)) u := (hsq.div_const 2).neg
      have hder : -(2 * u / 2) = -u := by ring
      rwa [hder] at hdiv
    have hexp := hexp_arg.exp
    have hmul := hexp.mul (Real.hasDerivAt_cosh u)
    have hder : Real.exp (-(u ^ 2 / 2)) * (-u) * Real.cosh u +
        Real.exp (-(u ^ 2 / 2)) * Real.sinh u =
        Real.exp (-(u ^ 2 / 2)) * (Real.sinh u - u * Real.cosh u) := by ring
    rwa [hder] at hmul
  have hf2_anti : AntitoneOn f2 (Set.Ici 0) := by
    refine antitoneOn_of_deriv_nonpos (convex_Ici 0) ?_ ?_ ?_
    · exact (Real.continuous_exp.comp (continuous_neg.comp ((continuous_pow 2).div_const 2))).mul
        Real.continuous_cosh |>.continuousOn
    · exact fun u _ => (hf2_deriv u).differentiableAt.differentiableWithinAt
    · intro u hu
      have hu0 : 0 ≤ u := interior_subset hu
      rw [(hf2_deriv u).deriv]
      have hfn := hf1_nonneg u hu0
      dsimp [f1] at hfn
      exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (by linarith)
  have hf2_le : f2 x ≤ 1 := by
    have h0 : f2 0 = 1 := by simp [f2]
    rw [← h0]
    exact hf2_anti (by norm_num : (0 : ℝ) ∈ Set.Ici 0) hx hx
  have hmul : Real.cosh x = f2 x * Real.exp (x ^ 2 / 2) := by
    dsimp [f2]
    rw [mul_comm (Real.exp (-(x ^ 2 / 2))) (Real.cosh x), mul_assoc, ← Real.exp_add,
      neg_add_cancel, Real.exp_zero, mul_one]
  rw [hmul]
  nlinarith [Real.exp_pos (x ^ 2 / 2)]

private lemma avg_exp_score (t : ℕ) (lam : ℝ) (hlam : 0 ≤ lam) :
    avg (fun w : Fin t → Bool => Real.exp (lam * score w)) ≤ Real.exp (t * lam ^ 2 / 2) := by
  unfold avg
  have hsum :
      ∑ w : Fin t → Bool, Real.exp (lam * score w) =
        (Real.exp lam + Real.exp (-lam)) ^ t := by
    have hprod : ∀ w : Fin t → Bool,
        Real.exp (lam * score w) = ∏ i : Fin t, Real.exp (lam * if w i then 1 else -1) := by
      intro w
      rw [score, Finset.mul_sum, Real.exp_sum]
    simp_rw [hprod]
    have hps := (Fintype.prod_sum (fun (_ : Fin t) (b : Bool) =>
      Real.exp (lam * if b then 1 else -1))).symm
    have hbool : (∑ b : Bool, Real.exp (lam * if b then (1 : ℝ) else -1)) =
        Real.exp lam + Real.exp (-lam) := by
      have htrue : (if (true : Bool) then (1 : ℝ) else -1) = 1 := rfl
      have hfalse : (if (false : Bool) then (1 : ℝ) else -1) = -1 := rfl
      rw [Fintype.sum_bool, htrue, hfalse, mul_one, mul_neg_one]
    calc
      ∑ w : Fin t → Bool, ∏ i : Fin t, Real.exp (lam * if w i then 1 else -1)
          = ∏ _ : Fin t, ∑ b : Bool, Real.exp (lam * if b then (1 : ℝ) else -1) := hps
      _ = ∏ _ : Fin t, (Real.exp lam + Real.exp (-lam)) :=
            Finset.prod_congr rfl fun _ _ => hbool
      _ = (Real.exp lam + Real.exp (-lam)) ^ t := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  have hcard : (Fintype.card (Fin t → Bool) : ℝ) = 2 ^ t := by
    simp [Fintype.card_pi, Fintype.card_bool]
  rw [hsum, hcard, ← div_pow]
  have hcosh : (Real.exp lam + Real.exp (-lam)) / 2 = Real.cosh lam := (Real.cosh_eq lam).symm
  rw [hcosh]
  calc
    (Real.cosh lam) ^ t ≤ (Real.exp (lam ^ 2 / 2)) ^ t :=
        pow_le_pow_left₀ (Real.cosh_pos lam).le (cosh_le_exp_sq_div_two lam hlam) t
    _ = Real.exp (t * (lam ^ 2 / 2)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (t * lam ^ 2 / 2) := by ring_nf

private lemma upper_bound_massart (k t : ℕ) (hk : 0 < k) (ht : 0 < t) :
    M k t ≤ Real.sqrt (2 * t * Real.log k) := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [M_one_left]
    simp
  have hk2 : 2 ≤ k := by omega
  have hlog_pos : 0 < Real.log k := Real.log_pos (by exact_mod_cast hk2)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast ht
  let lam : ℝ := Real.sqrt (2 * Real.log k / t)
  have hlam_pos : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  let Ω := Fin k → Fin t → Bool
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := by positivity
  have hjensen :
      Real.exp (lam * M k t) ≤
        avg (fun a : Ω => Real.exp (lam * best (fun i => score (a i)))) := by
    have hpt : ∀ a : Ω,
        lam * best (fun i => score (a i)) - lam * M k t + 1 ≤
          Real.exp (lam * best (fun i => score (a i))) / Real.exp (lam * M k t) := by
      intro a
      rw [← Real.exp_sub]
      exact Real.add_one_le_exp _
    have hsum_pt : (Fintype.card Ω : ℝ) ≤
        (∑ a : Ω, Real.exp (lam * best (fun i => score (a i)))) / Real.exp (lam * M k t) := by
      have h1 := Finset.sum_le_sum fun a (_ : a ∈ (Finset.univ : Finset Ω)) => hpt a
      have hsum_score : ∑ a : Ω, lam * best (fun i => score (a i)) =
          (Fintype.card Ω : ℝ) * (lam * M k t) := by
        rw [← Finset.mul_sum]
        have hM : ∑ a : Ω, best (fun i => score (a i)) = (Fintype.card Ω : ℝ) * M k t := by
          unfold M avg
          dsimp [Ω] at *
          field_simp [hcard_pos.ne']
        rw [hM]; ring
      have hL : ∑ a : Ω, (lam * best (fun i => score (a i)) - lam * M k t + 1) =
          (Fintype.card Ω : ℝ) := by
        simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
          Finset.card_univ, nsmul_eq_mul, mul_one, hsum_score]
        ring
      rw [hL, ← Finset.sum_div] at h1
      exact h1
    unfold avg
    rw [le_div_iff₀ hcard_pos]
    rw [le_div_iff₀ (Real.exp_pos _)] at hsum_pt
    linarith
  have hbest_le_sum : ∀ a : Ω,
      Real.exp (lam * best (fun i => score (a i))) ≤ ∑ i : Fin k, Real.exp (lam * score (a i)) := by
    intro a
    rw [best_eq_sup hk]
    rcases Finset.exists_mem_eq_sup' ⟨⟨0, hk⟩, Finset.mem_univ _⟩ (fun i => score (a i)) with
      ⟨i₀, _, hi₀⟩
    rw [hi₀]
    exact Finset.single_le_sum (fun i _ => (Real.exp_pos (lam * score (a i))).le) (Finset.mem_univ i₀)
  have havg_sum :
      avg (fun a : Ω => ∑ i : Fin k, Real.exp (lam * score (a i))) =
        (k : ℝ) * avg (fun w : Fin t → Bool => Real.exp (lam * score w)) := by
    unfold avg
    rw [Finset.sum_comm, Finset.sum_div]
    have hi_avg : ∀ i : Fin k,
        (∑ a : Ω, Real.exp (lam * score (a i))) / (Fintype.card Ω : ℝ) =
          (∑ w : Fin t → Bool, Real.exp (lam * score w)) / (Fintype.card (Fin t → Bool) : ℝ) := by
      intro i
      let e : (Fin t → Bool) × ({j : Fin k // j ≠ i} → Fin t → Bool) ≃ (Fin k → Fin t → Bool) :=
        { toFun := fun p j => if hj : j = i then p.1 else p.2 ⟨j, hj⟩
          invFun := fun a => (a i, fun j => a j.1)
          left_inv := fun p => Prod.ext (dif_pos rfl) (funext fun j => dif_neg j.2)
          right_inv := fun a => by
            ext j _
            dsimp
            by_cases hj : j = i
            · simp [hj]
            · simp [hj] }
      have hcard_e : Fintype.card (Fin t → Bool) * Fintype.card ({j : Fin k // j ≠ i} → Fin t → Bool) =
          Fintype.card Ω := by
        calc
          Fintype.card (Fin t → Bool) * Fintype.card ({j : Fin k // j ≠ i} → Fin t → Bool)
              = Fintype.card ((Fin t → Bool) × ({j : Fin k // j ≠ i} → Fin t → Bool)) :=
                  (Fintype.card_prod _ _).symm
          _ = Fintype.card Ω := Fintype.card_congr e
      have h1 :
          ∑ a : Ω, Real.exp (lam * score (a i)) =
            (Fintype.card ({j : Fin k // j ≠ i} → Fin t → Bool) : ℝ) *
              ∑ w : Fin t → Bool, Real.exp (lam * score w) := by
        rw [← Fintype.sum_equiv e
          (fun p => Real.exp (lam * score ((e p) i)))
          (fun a => Real.exp (lam * score (a i))) (fun _ => rfl)]
        have he_i : ∀ p : (Fin t → Bool) × ({j : Fin k // j ≠ i} → Fin t → Bool),
            (e p) i = p.1 := fun p => by
          change (if hj : i = i then p.1 else p.2 ⟨i, hj⟩) = p.1
          exact dif_pos rfl
        simp_rw [he_i]
        rw [Fintype.sum_prod_type_right]
        simp [Finset.sum_const, nsmul_eq_mul]
      rw [h1, ← hcard_e, Nat.cast_mul]
      have hne1 : (Fintype.card ({j : Fin k // j ≠ i} → Fin t → Bool) : ℝ) ≠ 0 := by positivity
      have hne2 : (Fintype.card (Fin t → Bool) : ℝ) ≠ 0 := by positivity
      field_simp [hne1, hne2]
    simp_rw [hi_avg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hexp_le :
      Real.exp (lam * M k t) ≤ (k : ℝ) * Real.exp (t * lam ^ 2 / 2) := by
    calc
      Real.exp (lam * M k t) ≤ avg (fun a : Ω => Real.exp (lam * best (fun i => score (a i)))) := hjensen
      _ ≤ avg (fun a : Ω => ∑ i : Fin k, Real.exp (lam * score (a i))) := by
            unfold avg
            exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hbest_le_sum a) hcard_pos.le
      _ = (k : ℝ) * avg (fun w : Fin t → Bool => Real.exp (lam * score w)) := havg_sum
      _ ≤ (k : ℝ) * Real.exp (t * lam ^ 2 / 2) :=
            mul_le_mul_of_nonneg_left (avg_exp_score t lam hlam_pos.le) (by positivity)
  have hlog_le : lam * M k t ≤ Real.log k + t * lam ^ 2 / 2 := by
    have hpos_rhs : 0 < (k : ℝ) * Real.exp (t * lam ^ 2 / 2) := by positivity
    have hlog := Real.log_le_log (Real.exp_pos _) hexp_le
    rwa [Real.log_exp, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp] at hlog
  have hdiv : M k t ≤ Real.log k / lam + t * lam / 2 := by
    have h := div_le_div_of_nonneg_right hlog_le hlam_pos.le
    rw [mul_div_cancel_left₀ _ hlam_pos.ne'] at h
    exact h.trans_eq (by field_simp [hlam_pos.ne'])
  have hsq_lam : lam ^ 2 = 2 * Real.log k / t := Real.sq_sqrt (by positivity)
  have hid : Real.log k / lam + t * lam / 2 = Real.sqrt (2 * t * Real.log k) := by
    have hlam2 : Real.sqrt (2 * t * Real.log k) = t * lam := by
      dsimp [lam]
      rw [show (2 : ℝ) * t * Real.log k = t ^ 2 * (2 * Real.log k / t) by field_simp [ht_pos.ne']]
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq ht_pos.le]
    rw [hlam2]
    have hEq : Real.log k / lam = t * lam / 2 := by
      rw [div_eq_div_iff hlam_pos.ne' (by norm_num : (2 : ℝ) ≠ 0)]
      calc
        Real.log k * 2 = t * (2 * Real.log k / t) := by field_simp [ht_pos.ne']
        _ = t * lam ^ 2 := by rw [hsq_lam]
        _ = t * lam * lam := by ring
    rw [hEq]
    ring
  linarith [hdiv, hid]

private lemma exp_one_gt_2718 : (2718 / 1000 : ℝ) < Real.exp 1 := by
  have hsum := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 1) 8
  have hval : (∑ n ∈ Finset.range 8, (1 : ℝ) ^ n / (Nat.factorial n : ℝ)) = 685 / 252 := by
    norm_num [Finset.sum_range_succ, Nat.factorial]
  rw [hval] at hsum
  linarith

private lemma seven_lt_exp_two : (7 : ℝ) < Real.exp 2 := by
  have h := exp_one_gt_2718
  have hsq : (2718 / 1000 : ℝ) ^ 2 < (Real.exp 1) ^ 2 :=
    pow_lt_pow_left₀ h (by norm_num) (by decide)
  have hexp : (Real.exp 1) ^ 2 = Real.exp 2 := by
    rw [← Real.exp_nat_mul]
    norm_num
  rw [hexp] at hsq
  linarith [show (7 : ℝ) < (2718 / 1000 : ℝ) ^ 2 by norm_num]

private lemma log_two_lt_25_36 : Real.log 2 < 25 / 36 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := exp_one_gt_2718
  have hpow : (2 : ℝ) ^ 36 < (Real.exp 1) ^ 25 := by
    have h25 : (2718 / 1000 : ℝ) ^ 25 < (Real.exp 1) ^ 25 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by decide)
    linarith [show (2 : ℝ) ^ 36 < (2718 / 1000 : ℝ) ^ 25 by norm_num]
  have hexp : (Real.exp (25 / 36 : ℝ)) ^ 36 = (Real.exp 1) ^ 25 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  rw [← hexp] at hpow
  exact lt_of_pow_lt_pow_left₀ 36 (Real.exp_pos _).le hpow

private lemma log_two_lt_7_10 : Real.log 2 < 7 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := exp_one_gt_2718
  have hpow : (2 : ℝ) ^ 10 < (Real.exp 1) ^ 7 := by
    have h7 : (2718 / 1000 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by decide)
    linarith [show (2 : ℝ) ^ 10 < (2718 / 1000 : ℝ) ^ 7 by norm_num]
  have hexp : (Real.exp (7 / 10 : ℝ)) ^ 10 = (Real.exp 1) ^ 7 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  rw [← hexp] at hpow
  exact lt_of_pow_lt_pow_left₀ 10 (Real.exp_pos _).le hpow

private lemma log_three_lt_11_10 : Real.log 3 < 11 / 10 := by
  rw [Real.log_lt_iff_lt_exp (by norm_num)]
  have h1 := exp_one_gt_2718
  have hpow : (3 : ℝ) ^ 10 < (Real.exp 1) ^ 11 := by
    have h11 : (2718 / 1000 : ℝ) ^ 11 < (Real.exp 1) ^ 11 :=
      pow_lt_pow_left₀ h1 (by norm_num) (by decide)
    linarith [show (3 : ℝ) ^ 10 < (2718 / 1000 : ℝ) ^ 11 by norm_num]
  have hexp : (Real.exp (11 / 10 : ℝ)) ^ 10 = (Real.exp 1) ^ 11 := by
    rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
    norm_num
  rw [← hexp] at hpow
  exact lt_of_pow_lt_pow_left₀ 10 (Real.exp_pos _).le hpow

private lemma sqrt_two_div_two_lt_three_fourth : Real.sqrt 2 / 2 < 3 / 4 := by
  have h : Real.sqrt 2 < 3 / 2 := Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)
  linarith

private lemma M_two_sq_ge (m : ℕ) (hm : 2 ≤ m) : (9 / 32 : ℝ) * m ≤ M 2 m ^ 2 := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases hm1 : m = 1
    · subst hm1
      have hcb2 : Nat.centralBinom 2 = 6 := by decide
      rw [M_two, hcb2]
      norm_num
    · have hm2 : 2 ≤ m := by omega
      have ih' := ih hm2
      have hratio : M 2 (m + 1) = ((2 * (m : ℝ) + 1) / (2 * m)) * M 2 m := by
        rw [M_two, M_two]
        have hm0 : (m : ℝ) ≠ 0 := by positivity
        have hmpos : 0 < m := by omega
        have hcb : (m + 1) * Nat.centralBinom (m + 1) = 2 * (2 * m + 1) * Nat.centralBinom m := by
          have h1 := succ_mul_choose_eq' (2 * m + 1) m
          have h2 : Nat.centralBinom (m + 1) = Nat.choose (2 * m + 2) (m + 1) := rfl
          have h3 : (m + 1) * Nat.choose (2 * m + 2) (m + 1) =
              (2 * m + 2) * Nat.choose (2 * m + 1) m := h1.symm
          have h4 := succ_mul_choose_eq' (2 * m) m
          have h5 : (m + 1) * Nat.choose (2 * m + 1) (m + 1) =
              (2 * m + 1) * Nat.choose (2 * m) m := h4.symm
          have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
            have := Nat.choose_symm (n := 2 * m + 1) (k := m + 1) (by omega)
            rw [show 2 * m + 1 - (m + 1) = m by omega] at this
            exact this.symm
          rw [← hsym] at h3
          rw [h2, h3, show 2 * m + 2 = 2 * (m + 1) by ring, mul_assoc, h5]
          change 2 * ((2 * m + 1) * Nat.centralBinom m) = _
          ring
        have hcbr : ((m + 1 : ℕ) : ℝ) * (Nat.centralBinom (m + 1) : ℝ) =
            2 * (2 * (m : ℝ) + 1) * (Nat.centralBinom m : ℝ) := by
          exact_mod_cast hcb
        rw [pow_succ]
        field_simp [hm0]
        push_cast at hcbr ⊢
        nlinarith [hcbr]
      rw [hratio, mul_pow]
      have hmpos : (0 : ℝ) < m := by positivity
      have hsucc : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
      rw [hsucc]
      calc
        (9 / 32 : ℝ) * ((m : ℝ) + 1)
            ≤ ((2 * (m : ℝ) + 1) / (2 * m)) ^ 2 * ((9 / 32 : ℝ) * m) := by
              have hdiv : ((2 * (m : ℝ) + 1) / (2 * m)) ^ 2 * m =
                  m + 1 + 1 / (4 * m) := by
                field_simp [hmpos.ne']
                ring
              have hnonneg : (0 : ℝ) ≤ 1 / (4 * m) := by positivity
              nlinarith
        _ ≤ ((2 * (m : ℝ) + 1) / (2 * m)) ^ 2 * M 2 m ^ 2 := by
              gcongr

private lemma M_two_ge_sqrt (m : ℕ) (hm : 2 ≤ m) :
    Real.sqrt ((9 / 32 : ℝ) * m) ≤ M 2 m := by
  have hsq := M_two_sq_ge m hm
  have hMnn : 0 ≤ M 2 m := by
    have := M_mono_left (by decide : 0 < 1) (by decide : 1 ≤ 2) m
    rwa [M_one_left] at this
  exact Real.sqrt_le_iff.mpr ⟨hMnn, hsq⟩

private lemma lower_bound_dense {k t : ℕ} (hk : 0 < k) (ht : 0 < t)
    (hgt : 2 * (t : ℝ) < Real.log k) :
    Real.sqrt 2 / 2 * t ≤ M k t := by
  let Ω := Fin k → Fin t → Bool
  have hcard_pos : (0 : ℝ) < Fintype.card Ω := by positivity
  have hexp_lt : Real.exp (2 * t) < k :=
    (Real.lt_log_iff_exp_lt (by exact_mod_cast hk)).mp hgt
  have hpow7 : (7 : ℝ) ^ t < k := by
    have h7 : (7 : ℝ) ^ t < (Real.exp 2) ^ t := pow_lt_pow_left₀ seven_lt_exp_two (by norm_num) ht.ne'
    have hexp : (Real.exp 2) ^ t = Real.exp (2 * t) := by
      rw [← Real.exp_nat_mul]; ring_nf
    linarith
  have hk8 : 8 ≤ k := by
    have h7k : (7 : ℝ) < k := by
      have h71 : (7 : ℝ) ≤ (7 : ℝ) ^ t := by
        calc (7 : ℝ) = 7 ^ 1 := (pow_one 7).symm
        _ ≤ 7 ^ t := pow_le_pow_right₀ (by norm_num) ht
      linarith
    have h7k_nat : 7 < k := by exact_mod_cast h7k
    omega
  have h4k : (4 : ℝ) ^ t ≤ k := by
    have h47 : (4 : ℝ) ^ t ≤ (7 : ℝ) ^ t := pow_le_pow_left₀ (by norm_num) (by norm_num) t
    linarith
  let allTrue : Ω → Prop := fun a => ∃ i : Fin k, a i = fun _ => true
  let allNeg : Ω → Prop := fun a => ∀ i : Fin k, scoreZ (a i) < 0
  have hpt : ∀ a : Ω,
      (t : ℝ) * (if allTrue a then 1 else 0) - (t : ℝ) * (if allNeg a then 1 else 0) ≤
        best (fun i => score (a i)) := by
    intro a
    rw [best_eq_cast_bestZ hk]
    by_cases hT : allTrue a
    · rcases hT with ⟨i₀, hi₀⟩
      have hpos_i0 : scoreZ (a i₀) = t := by
        simp [scoreZ, hi₀]
      have hnN : ¬ allNeg a := fun h => by
        have := h i₀
        omega
      rw [if_pos ⟨i₀, hi₀⟩, if_neg hnN]
      have hle : (t : ℝ) ≤ bestZ hk a := by
        exact_mod_cast (hpos_i0 ▸ Finset.le_sup' (fun i => scoreZ (a i)) (Finset.mem_univ i₀) :
          (t : ℤ) ≤ bestZ hk a)
      linarith
    · rw [if_neg hT, mul_zero, zero_sub]
      by_cases hN : allNeg a
      · rw [if_pos hN, mul_one]
        exact_mod_cast (bestZ_bounds hk a).1
      · rw [if_neg hN, mul_zero, neg_zero]
        dsimp [allNeg] at hN
        push Not at hN
        rcases hN with ⟨i₀, hi₀⟩
        have hle : (0 : ℤ) ≤ bestZ hk a :=
          le_trans hi₀ (Finset.le_sup' (fun i => scoreZ (a i)) (Finset.mem_univ i₀))
        exact_mod_cast hle
  have hsum_ge :
      (t : ℝ) * (avg (fun a : Ω => if allTrue a then 1 else 0) -
        avg (fun a : Ω => if allNeg a then 1 else 0)) ≤ M k t := by
    dsimp only [M, avg]
    rw [mul_sub, ← mul_div_assoc, ← mul_div_assoc, ← sub_div, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_sub_distrib]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun a _ => hpt a) hcard_pos.le
  have hP_allTrue :
      1 - (1 - ((2 : ℝ) ^ t)⁻¹) ^ k ≤ avg (fun a : Ω => if allTrue a then 1 else 0) := by
    unfold avg
    let notAllTrue := Finset.univ.filter (fun a : Ω => ¬ allTrue a)
    have hcomp :
        (∑ a : Ω, if allTrue a then (1 : ℝ) else 0) =
          (Fintype.card Ω : ℝ) - (notAllTrue.card : ℝ) := by
      have h1 : (∑ a : Ω, if allTrue a then (1 : ℝ) else 0) +
          (∑ a : Ω, if ¬ allTrue a then (1 : ℝ) else 0) = (Fintype.card Ω : ℝ) := by
        rw [← Finset.sum_add_distrib]
        have hpt1 : ∀ a : Ω, (if allTrue a then (1 : ℝ) else 0) +
            (if ¬ allTrue a then (1 : ℝ) else 0) = 1 := fun a => by by_cases h : allTrue a <;> simp [h]
        calc
          ∑ a : Ω, ((if allTrue a then (1 : ℝ) else 0) + if ¬ allTrue a then (1 : ℝ) else 0)
              = ∑ _ : Ω, (1 : ℝ) := Finset.sum_congr rfl fun a _ => hpt1 a
          _ = (Fintype.card Ω : ℝ) := by simp
      have h2 : (∑ a : Ω, if ¬ allTrue a then (1 : ℝ) else 0) = (notAllTrue.card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      linarith
    have hnot_card : (notAllTrue.card : ℝ) = ((2 : ℝ) ^ t - 1) ^ k := by
      let Wne := {w : Fin t → Bool // w ≠ fun _ => true}
      let e : notAllTrue ≃ (Fin k → Wne) :=
        { toFun := fun a i => ⟨a.1 i, fun h => (Finset.mem_filter.mp a.2).2 ⟨i, h⟩⟩
          invFun := fun f => ⟨fun i => (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun ⟨i, hi⟩ => (f i).2 hi⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hce := Fintype.card_congr e
      rw [Fintype.card_coe] at hce
      have hW_sum : Fintype.card Wne + 1 = 2 ^ t := by
        let eW : (Wne ⊕ Unit) ≃ (Fin t → Bool) :=
          { toFun := Sum.elim Subtype.val (fun _ _ => true)
            invFun := fun w => if h : w = fun _ => true then Sum.inr () else Sum.inl ⟨w, h⟩
            left_inv := fun x => by
              cases x with
              | inl w => simp [w.2]
              | inr u => simp
            right_inv := fun w => by
              by_cases h : w = fun _ => true <;> simp [h] }
        have hc := Fintype.card_congr eW
        rw [Fintype.card_sum, Fintype.card_unit, Fintype.card_pi] at hc
        simpa [Fintype.card_bool] using hc
      have hW : Fintype.card Wne = 2 ^ t - 1 := by omega
      rw [hce, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, hW,
        Nat.cast_pow]
      have hpow_ge : 1 ≤ 2 ^ t := Nat.one_le_pow t 2 (by decide)
      rw [Nat.cast_sub hpow_ge]
      norm_num
    have hcard_omega : (Fintype.card Ω : ℝ) = ((2 : ℝ) ^ t) ^ k := by
      simp [Ω, Fintype.card_pi, Fintype.card_bool]
    rw [hcomp, hnot_card, hcard_omega, sub_div, div_self (by positivity), ← div_pow, sub_div,
      div_self (by positivity), one_div]
  have hP_allNeg :
      avg (fun a : Ω => if allNeg a then 1 else 0) ≤ 1 / 256 := by
    unfold avg
    let Sneg := Finset.univ.filter (fun w : Fin t → Bool => scoreZ w < 0)
    have hSneg_card : (Sneg.card : ℝ) ≤ (2 : ℝ) ^ t / 2 := by
      let f : (Fin t → Bool) → (Fin t → Bool) := fun w j => !(w j)
      have hinj : ∀ w₁ ∈ Sneg, ∀ w₂ ∈ Sneg, f w₁ = f w₂ → w₁ = w₂ := by
        intro w₁ _ w₂ _ h
        ext j
        have := congrFun h j
        simpa [f] using this
      have himg : Finset.image f Sneg ⊆ Snegᶜ := by
        intro w hw
        rcases Finset.mem_image.mp hw with ⟨w₀, hw₀, rfl⟩
        rw [Finset.mem_compl, Finset.mem_filter]
        intro hbad
        have h1 := (Finset.mem_filter.mp hw₀).2
        have h2 : scoreZ (f w₀) = -scoreZ w₀ := by
          have := score_not w₀
          rw [score_eq_scoreZ, score_eq_scoreZ] at this
          exact_mod_cast this
        omega
      have hle : Sneg.card ≤ (Snegᶜ).card :=
        (Finset.card_image_of_injOn hinj).symm ▸ Finset.card_le_card himg
      have htot : Sneg.card + (Snegᶜ).card = 2 ^ t := by
        rw [Finset.card_add_card_compl, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
      have h2le : 2 * Sneg.card ≤ 2 ^ t := by omega
      have h2ler : (2 : ℝ) * (Sneg.card : ℝ) ≤ (2 : ℝ) ^ t := by exact_mod_cast h2le
      linarith
    let S_a := Finset.univ.filter (fun a : Ω => allNeg a)
    have hSa_card : (S_a.card : ℝ) = (Sneg.card : ℝ) ^ k := by
      let e : S_a ≃ (Fin k → Sneg) :=
        { toFun := fun a i => ⟨a.1 i, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            (Finset.mem_filter.mp a.2).2 i⟩⟩
          invFun := fun f => ⟨fun i => (f i).1, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
            fun i => (Finset.mem_filter.mp (f i).2).2⟩⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl }
      have hce := Fintype.card_congr e
      rw [Fintype.card_coe] at hce
      rw [hce, Fintype.card_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Fintype.card_coe, Nat.cast_pow]
    have hsum_eq : (∑ a : Ω, if allNeg a then (1 : ℝ) else 0) = (S_a.card : ℝ) := by
      simp [S_a, Finset.sum_boole]
    have hcard_omega : (Fintype.card Ω : ℝ) = ((2 : ℝ) ^ t) ^ k := by
      simp [Ω, Fintype.card_pi, Fintype.card_bool]
    rw [hsum_eq, hSa_card, hcard_omega, ← div_pow]
    have hbase : (Sneg.card : ℝ) / (2 : ℝ) ^ t ≤ 1 / 2 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    calc
      ((Sneg.card : ℝ) / (2 : ℝ) ^ t) ^ k ≤ (1 / 2 : ℝ) ^ k :=
          pow_le_pow_left₀ (by positivity) hbase k
      _ ≤ (1 / 2 : ℝ) ^ 8 := pow_le_pow_of_le_one (by norm_num) (by norm_num) hk8
      _ = 1 / 256 := by norm_num
  have hexp_tail : (1 - ((2 : ℝ) ^ t)⁻¹) ^ k ≤ 1 / 7 := by
    have h1 : 1 - ((2 : ℝ) ^ t)⁻¹ ≤ Real.exp (-((2 : ℝ) ^ t)⁻¹) := by
      linarith [Real.add_one_le_exp (-((2 : ℝ) ^ t)⁻¹)]
    have hpow : (1 - ((2 : ℝ) ^ t)⁻¹) ^ k ≤ (Real.exp (-((2 : ℝ) ^ t)⁻¹)) ^ k := by
      refine pow_le_pow_left₀ ?_ h1 k
      have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ t := one_le_pow₀ (by norm_num)
      linarith [inv_le_one_of_one_le₀ hge1]
    have harg : (k : ℝ) * ((2 : ℝ) ^ t)⁻¹ ≥ 2 := by
      have h2le : (2 : ℝ) ≤ (2 : ℝ) ^ t := by
        calc (2 : ℝ) = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ t := pow_le_pow_right₀ (by norm_num) ht
      have hsq : ((2 : ℝ) ^ t) ^ 2 = (4 : ℝ) ^ t := by
        rw [← pow_mul, mul_comm, pow_mul]
        norm_num
      rw [ge_iff_le, le_mul_inv_iff₀ (by positivity)]
      nlinarith [h4k, hsq, h2le]
    have hexp_le : (Real.exp (-((2 : ℝ) ^ t)⁻¹)) ^ k ≤ Real.exp (-2) := by
      rw [← Real.exp_nat_mul]
      refine Real.exp_le_exp.mpr ?_
      linarith [show (k : ℝ) * -((2 : ℝ) ^ t)⁻¹ = -((k : ℝ) * ((2 : ℝ) ^ t)⁻¹) by ring]
    have hexp2 : Real.exp (-2 : ℝ) < 1 / 7 := by
      rw [Real.exp_neg, inv_eq_one_div, one_div_lt_one_div (Real.exp_pos 2) (by norm_num)]
      exact seven_lt_exp_two
    linarith
  have hcoeff : 3 / 4 ≤ 1 - (1 - ((2 : ℝ) ^ t)⁻¹) ^ k - avg (fun a : Ω => if allNeg a then 1 else 0) := by
    linarith
  have ht_pos : (0 : ℝ) ≤ t := by positivity
  calc
    Real.sqrt 2 / 2 * t ≤ 3 / 4 * t := by nlinarith [sqrt_two_div_two_lt_three_fourth, ht_pos]
    _ ≤ (t : ℝ) * (avg (fun a : Ω => if allTrue a then 1 else 0) -
          avg (fun a : Ω => if allNeg a then 1 else 0)) := by nlinarith [hcoeff, ht_pos]
    _ ≤ M k t := hsum_ge

private lemma lower_bound_sparse {k t : ℕ} (hk : 0 < k) (ht : 0 < t)
    (hle : Real.log k ≤ 2 * t) :
    Real.sqrt ((t : ℝ) * Real.log k) / 2 ≤ M k t := by
  by_cases hk1 : k = 1
  · subst hk1
    rw [M_one_left]
    simp
  have hk2 : 2 ≤ k := by omega
  by_cases hlt : k < 2 ^ t
  · let r := Nat.log 2 k
    have hr_pos : 0 < r := Nat.log_pos (by decide) hk2
    have h2r_le : 2 ^ r ≤ k := Nat.pow_log_le_self 2 hk.ne'
    have hk_lt_2r1 : k < 2 ^ (r + 1) := Nat.lt_pow_succ_log_self (by decide) k
    have hr_lt_t : r < t := by
      by_contra hge
      have h1 : t ≤ r := by omega
      have h2 : 2 ^ t ≤ 2 ^ r := Nat.pow_le_pow_right (by decide) h1
      omega
    have hlog_k_lt : Real.log k < ((r : ℝ) + 1) * Real.log 2 := by
      have hk_r : (k : ℝ) < (2 : ℝ) ^ (r + 1) := by exact_mod_cast hk_lt_2r1
      have h1 := Real.log_lt_log (by positivity) hk_r
      rw [Real.log_pow] at h1
      push_cast at h1
      exact h1
    have hM_ge_r : M (2 ^ r) t ≤ M k t := M_mono_left (pow_pos (by decide) r) h2r_le t
    by_cases hr1 : r = 1
    · have hk_le_3 : k ≤ 3 := by rw [hr1] at hk_lt_2r1; omega
      have ht2 : 2 ≤ t := by omega
      have hlog3 : Real.log k ≤ Real.log 3 :=
        Real.log_le_log (by positivity) (by exact_mod_cast hk_le_3)
      have hM2t : Real.sqrt ((9 / 32 : ℝ) * t) ≤ M 2 t := M_two_ge_sqrt t ht2
      have hcomp : (t : ℝ) * Real.log k / 4 ≤ (9 / 32 : ℝ) * t := by
        have ht_nn : (0 : ℝ) ≤ t := by positivity
        nlinarith [log_three_lt_11_10, hlog3, ht_nn]
      have hsqrt : Real.sqrt ((t : ℝ) * Real.log k) / 2 ≤ Real.sqrt ((9 / 32 : ℝ) * t) := by
        rw [show Real.sqrt ((t : ℝ) * Real.log k) / 2 = Real.sqrt ((t : ℝ) * Real.log k / 4) by
          rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        exact Real.sqrt_le_sqrt hcomp
      have hM2 : M 2 t ≤ M k t := by simpa [hr1] using hM_ge_r
      linarith
    · have hr2 : 2 ≤ r := by omega
      let q := t / r
      let rem := t % r
      have hdiv_mod : rem + r * q = t := by
        have := Nat.mod_add_div t r
        simpa [q, rem, mul_comm] using this
      have hrem_lt : rem < r := Nat.mod_lt t hr_pos
      have hq_pos : 0 < q := Nat.div_pos (by omega) hr_pos
      have hblock : (rem : ℝ) * M 2 (q + 1) + ((r - rem : ℕ) : ℝ) * M 2 q ≤ M (2 ^ r) t := by
        by_cases hrem0 : rem = 0
        · have ht_eq : r * q = t := by omega
          have hpow := M_pow_superadd r 2 q hr_pos (by decide)
          rw [ht_eq] at hpow
          simpa [hrem0] using hpow
        · have hrem_pos : 0 < rem := Nat.pos_of_ne_zero hrem0
          have hrrem_pos : 0 < r - rem := by omega
          have h1 := M_pow_superadd rem 2 (q + 1) hrem_pos (by decide)
          have h2 := M_pow_superadd (r - rem) 2 q hrrem_pos (by decide)
          have hsup := M_mul_superadd (s := rem * (q + 1)) (t := (r - rem) * q)
            (pow_pos (by decide : 0 < 2) rem) (pow_pos (by decide : 0 < 2) (r - rem))
          have hexp_k : 2 ^ rem * 2 ^ (r - rem) = 2 ^ r := by
            rw [← pow_add, Nat.add_sub_cancel' hrem_lt.le]
          have hexp_t : rem * (q + 1) + (r - rem) * q = t := by
            have hrm : rem + (r - rem) = r := Nat.add_sub_cancel' hrem_lt.le
            calc
              rem * (q + 1) + (r - rem) * q = rem + (rem + (r - rem)) * q := by ring
              _ = rem + r * q := by rw [hrm]
              _ = t := hdiv_mod
          rw [hexp_k, hexp_t] at hsup
          linarith
      have hrhs_bound : Real.sqrt ((t : ℝ) * Real.log k) / 2 ≤
          Real.sqrt ((t : ℝ) * (((r : ℝ) + 1) * Real.log 2) / 4) := by
        rw [show Real.sqrt ((t : ℝ) * Real.log k) / 2 = Real.sqrt ((t : ℝ) * Real.log k / 4) by
          rw [Real.sqrt_div (by positivity), show (4 : ℝ) = 2 ^ 2 by norm_num,
            Real.sqrt_sq (by norm_num)]]
        refine Real.sqrt_le_sqrt ?_
        have ht_nn : (0 : ℝ) ≤ t := by positivity
        nlinarith [hlog_k_lt, ht_nn]
      by_cases hq1 : q = 1
      · have hrem_ge : 1 ≤ rem := by rw [hq1, mul_one] at hdiv_mod; omega
        have hM21 : M 2 1 = 1 / 2 := by rw [M_two]; norm_num [Nat.centralBinom]
        have hM22 : M 2 2 = 3 / 4 := by
          have hcb2 : Nat.centralBinom 2 = 6 := by decide
          rw [M_two, hcb2]; norm_num
        have hlhs_val : (rem : ℝ) * M 2 (q + 1) + ((r - rem : ℕ) : ℝ) * M 2 q =
            ((r : ℝ) + t) / 4 := by
          rw [hq1, hM22, hM21, Nat.cast_sub hrem_lt.le]
          have htd : (t : ℝ) = rem + r := by
            have : t = rem + r := by rw [← hdiv_mod, hq1, mul_one]
            exact_mod_cast this
          rw [htd]
          ring
        have hr_nn : (0 : ℝ) ≤ (r : ℝ) + t := by positivity
        have hsq_goal : (t : ℝ) * (((r : ℝ) + 1) * Real.log 2) / 4 ≤ (((r : ℝ) + t) / 4) ^ 2 := by
          by_cases hr2eq : r = 2
          · have hteq : t = 3 := by
              rw [hr2eq, hq1, mul_one] at hdiv_mod
              rw [hr2eq] at hrem_lt
              omega
            rw [hr2eq, hteq]
            norm_num
            linarith [log_two_lt_25_36]
          · have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (by omega : 3 ≤ r)
            have ht_nn : (0 : ℝ) ≤ t := by positivity
            have h1 : (((r : ℝ) + 1) * Real.log 2) ≤ r := by
              have h7 : ((r : ℝ) + 1) * Real.log 2 ≤ ((r : ℝ) + 1) * (7 / 10) :=
                mul_le_mul_of_nonneg_left log_two_lt_7_10.le (by positivity)
              linarith [h7, hr3]
            have h2 : (t : ℝ) * r / 4 ≤ (((r : ℝ) + t) / 4) ^ 2 := by
              have hid : (((r : ℝ) + t) / 4) ^ 2 - (t : ℝ) * r / 4 = (((r : ℝ) - t) / 4) ^ 2 := by
                ring
              have hsq : 0 ≤ (((r : ℝ) - t) / 4) ^ 2 := sq_nonneg _
              linarith
            have h3 : (t : ℝ) * (((r : ℝ) + 1) * Real.log 2) / 4 ≤ (t : ℝ) * r / 4 := by
              have : (t : ℝ) * (((r : ℝ) + 1) * Real.log 2) ≤ (t : ℝ) * r :=
                mul_le_mul_of_nonneg_left h1 ht_nn
              linarith
            linarith
        have hsqrt_le : Real.sqrt ((t : ℝ) * (((r : ℝ) + 1) * Real.log 2) / 4) ≤ ((r : ℝ) + t) / 4 :=
          Real.sqrt_le_iff.mpr ⟨by positivity, hsq_goal⟩
        linarith [hrhs_bound, hsqrt_le, hlhs_val, hblock, hM_ge_r]
      · have hq2 : 2 ≤ q := by omega
        have hM_q : Real.sqrt ((9 / 32 : ℝ) * q) ≤ M 2 q := M_two_ge_sqrt q hq2
        have hM_q1 : Real.sqrt ((9 / 32 : ℝ) * (q + 1)) ≤ M 2 (q + 1) := by
          simpa [Nat.cast_add, Nat.cast_one] using M_two_ge_sqrt (q + 1) (by omega)
        have hlhs_sqrt :
            Real.sqrt (9 / 32 : ℝ) * ((rem : ℝ) * Real.sqrt (q + 1) + ((r - rem : ℕ) : ℝ) * Real.sqrt q) ≤
              M (2 ^ r) t := by
          have h1 : Real.sqrt (9 / 32 : ℝ) * Real.sqrt (q + 1) ≤ M 2 (q + 1) := by
            rwa [← Real.sqrt_mul (by norm_num)]
          have h2 : Real.sqrt (9 / 32 : ℝ) * Real.sqrt q ≤ M 2 q := by
            rwa [← Real.sqrt_mul (by norm_num)]
          calc
            Real.sqrt (9 / 32 : ℝ) * ((rem : ℝ) * Real.sqrt (q + 1) + ((r - rem : ℕ) : ℝ) * Real.sqrt q)
                = (rem : ℝ) * (Real.sqrt (9 / 32 : ℝ) * Real.sqrt (q + 1)) +
                    ((r - rem : ℕ) : ℝ) * (Real.sqrt (9 / 32 : ℝ) * Real.sqrt q) := by ring
            _ ≤ (rem : ℝ) * M 2 (q + 1) + ((r - rem : ℕ) : ℝ) * M 2 q := by gcongr
            _ ≤ M (2 ^ r) t := hblock
        have hrem_nn : (0 : ℝ) ≤ rem := by positivity
        have hrrem_nn : (0 : ℝ) ≤ (r - rem : ℕ) := by positivity
        have hS_nn : 0 ≤ (rem : ℝ) * Real.sqrt (q + 1) + ((r - rem : ℕ) : ℝ) * Real.sqrt q := by
          positivity
        have htd : (t : ℝ) = r * q + rem := by exact_mod_cast hdiv_mod.symm.trans (by ring)
        have hmain_sq : (t : ℝ) * (((r : ℝ) + 1) * Real.log 2) / 4 ≤
            (9 / 32 : ℝ) * ((rem : ℝ) * Real.sqrt (q + 1) + ((r - rem : ℕ) : ℝ) * Real.sqrt q) ^ 2 := by
          by_cases hr2eq : r = 2
          · have hrem_le : rem < 2 := by rw [hr2eq] at hrem_lt; exact hrem_lt
            interval_cases rem
            · have hteq : (t : ℝ) = 2 * q := by rw [htd, hr2eq]; norm_num
              have hS2 : (2 * Real.sqrt q) ^ 2 = 4 * (q : ℝ) := by
                rw [mul_pow, Real.sq_sqrt (by positivity)]; ring
              rw [hr2eq, hteq]
              simp only [Nat.cast_zero, zero_mul, zero_add, Nat.sub_zero, Nat.cast_ofNat, hS2]
              have hmul : 2 * (q : ℝ) * (3 * Real.log 2) ≤ 2 * (q : ℝ) * (3 * (7 / 10)) := by
                have : 3 * Real.log 2 ≤ 3 * (7 / 10 : ℝ) := by linarith [log_two_lt_7_10]
                exact mul_le_mul_of_nonneg_left this (by positivity)
              linarith
            · have hS : (Real.sqrt ((q : ℝ) + 1) + Real.sqrt q) ^ 2 =
                  2 * (q : ℝ) + 1 + 2 * Real.sqrt ((q : ℝ) * (q + 1)) := by
                rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
                  mul_assoc, ← Real.sqrt_mul (by positivity), mul_comm ((q : ℝ) + 1) q]
                ring
              have hsqrt_q : (q : ℝ) + 1 / 4 ≤ Real.sqrt ((q : ℝ) * (q + 1)) := by
                refine Real.le_sqrt_of_sq_le ?_
                have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast (by omega : 1 ≤ q)
                have hid : (q : ℝ) * (q + 1) - (q + 1 / 4) ^ 2 = (1 / 2 : ℝ) * q - 1 / 16 := by ring
                linarith
              have hteq : (t : ℝ) = 2 * q + 1 := by rw [htd, hr2eq]; norm_num
              rw [hr2eq, hteq]
              simp only [one_mul, show ((2 - 1 : ℕ) : ℝ) = 1 by norm_num,
                show ((2 : ℕ) : ℝ) = 2 by norm_num, hS]
              have hq2r : (2 : ℝ) ≤ q := by exact_mod_cast hq2
              have hmul : (2 * (q : ℝ) + 1) * (((2 : ℝ) + 1) * Real.log 2) ≤
                  (2 * (q : ℝ) + 1) * (3 * (7 / 10)) := by
                have : ((2 : ℝ) + 1) * Real.log 2 ≤ 3 * (7 / 10 : ℝ) := by linarith [log_two_lt_7_10]
                exact mul_le_mul_of_nonneg_left this (by positivity)
              linarith [hmul, hsqrt_q, hq2r]
          · have hr3 : (3 : ℝ) ≤ r := by exact_mod_cast (by omega : 3 ≤ r)
            have hq2r : (2 : ℝ) ≤ q := by exact_mod_cast hq2
            have hsqrt_q : (q : ℝ) + 1 / 4 ≤ Real.sqrt ((q : ℝ) * (q + 1)) := by
              refine Real.le_sqrt_of_sq_le ?_
              have hq1r : (1 : ℝ) ≤ q := by linarith
              have hid : (q : ℝ) * (q + 1) - (q + 1 / 4) ^ 2 = (1 / 2 : ℝ) * q - 1 / 16 := by ring
              linarith
            have hsqrt_prod : Real.sqrt ((q : ℝ) + 1) * Real.sqrt q = Real.sqrt ((q : ℝ) * (q + 1)) := by
              rw [← Real.sqrt_mul (by positivity), mul_comm]
            have hS_sq :
                ((rem : ℝ) * Real.sqrt (q + 1) + ((r - rem : ℕ) : ℝ) * Real.sqrt q) ^ 2 =
                  (rem : ℝ) ^ 2 * (q + 1) + ((r : ℝ) - rem) ^ 2 * q +
                    2 * rem * ((r : ℝ) - rem) * Real.sqrt ((q : ℝ) * (q + 1)) := by
              calc
                ((rem : ℝ) * Real.sqrt (q + 1) + ((r - rem : ℕ) : ℝ) * Real.sqrt q) ^ 2
                    = (rem : ℝ) ^ 2 * (Real.sqrt ((q : ℝ) + 1)) ^ 2 +
                        ((r : ℝ) - rem) ^ 2 * (Real.sqrt q) ^ 2 +
                        2 * rem * ((r : ℝ) - rem) * (Real.sqrt ((q : ℝ) + 1) * Real.sqrt q) := by
                          rw [Nat.cast_sub hrem_lt.le]; ring
                _ = (rem : ℝ) ^ 2 * (q + 1) + ((r : ℝ) - rem) ^ 2 * q +
                      2 * rem * ((r : ℝ) - rem) * Real.sqrt ((q : ℝ) * (q + 1)) := by
                        rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hsqrt_prod]
            have hquad :
                (9 / 10 : ℝ) * r * t ≤
                  (rem : ℝ) ^ 2 * (q + 1) + ((r : ℝ) - rem) ^ 2 * q +
                    2 * rem * ((r : ℝ) - rem) * (q + 1 / 4) := by
              have hid : (rem : ℝ) ^ 2 * (q + 1) + ((r : ℝ) - rem) ^ 2 * q +
                  2 * rem * ((r : ℝ) - rem) * (q + 1 / 4) - (9 / 10 : ℝ) * r * (r * q + rem) =
                  (1 / 10 : ℝ) * r ^ 2 * (q - 1) + (1 / 50 : ℝ) * (5 * rem - 2 * r) ^ 2 +
                    (1 / 50 : ℝ) * r ^ 2 := by ring
              have hq1_nn : (0 : ℝ) ≤ (q : ℝ) - 1 := by linarith
              have hrhs_nn : 0 ≤ (1 / 10 : ℝ) * r ^ 2 * (q - 1) +
                  (1 / 50 : ℝ) * (5 * rem - 2 * r) ^ 2 + (1 / 50 : ℝ) * r ^ 2 := by positivity
              rw [htd]
              linarith [hid, hrhs_nn]
            have hS_ge : (9 / 10 : ℝ) * r * t ≤
                ((rem : ℝ) * Real.sqrt (q + 1) + ((r - rem : ℕ) : ℝ) * Real.sqrt q) ^ 2 := by
              rw [hS_sq]
              have hrrem_sub_nn : 0 ≤ (r : ℝ) - rem := by
                have : (rem : ℝ) ≤ r := by exact_mod_cast hrem_lt.le
                linarith
              have hprod_nn : 0 ≤ 2 * (rem : ℝ) * ((r : ℝ) - rem) := by positivity
              have hmono := mul_le_mul_of_nonneg_left hsqrt_q hprod_nn
              linarith [hquad, hmono]
            have hlog_cmp : (((r : ℝ) + 1) * Real.log 2) / 4 ≤ (81 / 320 : ℝ) * r := by
              have h7 : ((r : ℝ) + 1) * Real.log 2 ≤ ((r : ℝ) + 1) * (7 / 10) :=
                mul_le_mul_of_nonneg_left log_two_lt_7_10.le (by positivity)
              linarith [h7, hr3]
            have ht_nn : (0 : ℝ) ≤ t := by positivity
            calc
              (t : ℝ) * (((r : ℝ) + 1) * Real.log 2) / 4
                  = (t : ℝ) * ((((r : ℝ) + 1) * Real.log 2) / 4) := by ring
              _ ≤ (t : ℝ) * ((81 / 320 : ℝ) * r) := by gcongr
              _ = (9 / 32 : ℝ) * ((9 / 10 : ℝ) * r * t) := by ring
              _ ≤ (9 / 32 : ℝ) * ((rem : ℝ) * Real.sqrt (q + 1) + ((r - rem : ℕ) : ℝ) * Real.sqrt q) ^ 2 := by
                    gcongr
        have hsqrt_cmp : Real.sqrt ((t : ℝ) * (((r : ℝ) + 1) * Real.log 2) / 4) ≤
            Real.sqrt (9 / 32 : ℝ) * ((rem : ℝ) * Real.sqrt (q + 1) + ((r - rem : ℕ) : ℝ) * Real.sqrt q) := by
          refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
          rw [mul_pow, Real.sq_sqrt (by norm_num)]
          exact hmain_sq
        linarith [hrhs_bound, hsqrt_cmp, hlhs_sqrt, hM_ge_r]
  · have h2t_le : 2 ^ t ≤ k := Nat.le_of_not_lt hlt
    by_cases h3t : 3 ^ t ≤ k
    · have h1 := M_pow_superadd t 3 1 ht (by decide)
      have hM31 : M 3 1 = 3 / 4 := by rw [M_one_right 3 (by decide)]; norm_num
      have h2 := M_mono_left (pow_pos (by decide : 0 < 3) t) h3t t
      rw [hM31, mul_one] at h1
      have hM_ge : (3 / 4 : ℝ) * t ≤ M k t := by linarith
      have hsqrt_le : Real.sqrt ((t : ℝ) * Real.log k) / 2 ≤ (3 / 4 : ℝ) * t := by
        suffices h : Real.sqrt ((t : ℝ) * Real.log k) ≤ (3 / 2 : ℝ) * t by linarith
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        nlinarith [hle, sq_nonneg (t : ℝ)]
      linarith
    · have hlt3 : k < 3 ^ t := Nat.lt_of_not_le h3t
      let S : Finset (Fin (t + 1)) :=
        Finset.univ.filter (fun a => 3 ^ a.val * 2 ^ (t - a.val) ≤ k)
      have h0S : (⟨0, Nat.zero_lt_succ t⟩ : Fin (t + 1)) ∈ S := by
        simp [S, h2t_le]
      let a_fin := S.max' ⟨⟨0, Nat.zero_lt_succ t⟩, h0S⟩
      have ha_mem : a_fin ∈ S := Finset.max'_mem S _
      let a : ℕ := a_fin.val
      have ha_le : a ≤ t := Nat.lt_succ_iff.mp a_fin.isLt
      have ha_bound : 3 ^ a * 2 ^ (t - a) ≤ k := (Finset.mem_filter.mp ha_mem).2
      have ha_lt : a < t := by
        by_contra hnot
        have hat : a = t := by omega
        have h3t' : 3 ^ t ≤ k := by simpa [hat] using ha_bound
        exact absurd h3t' (Nat.not_le_of_gt hlt3)
      have ha1_not : (⟨a + 1, by omega⟩ : Fin (t + 1)) ∉ S := by
        intro hmem
        have hle_max := Finset.le_max' S _ hmem
        change a + 1 ≤ a at hle_max
        omega
      have hk_lt : k < 3 ^ (a + 1) * 2 ^ (t - a - 1) := by
        by_contra hnot
        have hle' : 3 ^ (a + 1) * 2 ^ (t - (a + 1)) ≤ k := by
          have h1 := Nat.le_of_not_lt hnot
          simpa [Nat.sub_sub] using h1
        exact ha1_not (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle'⟩)
      have hM21 : M 2 1 = 1 / 2 := by rw [M_one_right 2 (by decide)]; norm_num
      have hM31 : M 3 1 = 3 / 4 := by rw [M_one_right 3 (by decide)]; norm_num
      have hM2_tail : ((t - a : ℕ) : ℝ) * (1 / 2) ≤ M (2 ^ (t - a)) (t - a) := by
        have h := M_pow_superadd (t - a) 2 1 (by omega) (by decide)
        rwa [hM21, mul_one] at h
      have hM_prod : ((2 : ℝ) * t + a) / 4 ≤ M (3 ^ a * 2 ^ (t - a)) t := by
        by_cases ha0 : a = 0
        · rw [ha0] at hM2_tail ⊢
          rw [Nat.sub_zero] at hM2_tail ⊢
          rw [pow_zero, one_mul]
          linarith
        · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
          have hM3_head := M_pow_superadd a 3 1 ha_pos (by decide)
          rw [hM31, mul_one] at hM3_head
          have hsup := superadditive (3 ^ a) (2 ^ (t - a)) a (t - a)
            (pow_pos (by decide) a) (pow_pos (by decide) (t - a))
          have hat : a + (t - a) = t := by omega
          rw [hat] at hsup
          rw [Nat.cast_sub ha_le] at hM2_tail
          linarith
      have hM_ge : ((2 : ℝ) * t + a) / 4 ≤ M k t := by
        have hmono := M_mono_left
          (mul_pos (pow_pos (by decide) a) (pow_pos (by decide) (t - a))) ha_bound t
        linarith
      have hsqrt_le : Real.sqrt ((t : ℝ) * Real.log k) / 2 ≤ ((2 : ℝ) * t + a) / 4 := by
        suffices h : Real.sqrt ((t : ℝ) * Real.log k) ≤ ((2 : ℝ) * t + a) / 2 by linarith
        refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
        by_cases ht1 : t = 1
        · rw [ht1]
          have ha0 : a = 0 := by omega
          have hk2' : k = 2 := by
            have hk_lt3 : k < 3 := by rw [ht1, ha0] at hk_lt; simpa using hk_lt
            omega
          rw [ha0, hk2']
          norm_num
          linarith [log_two_lt_7_10]
        · have ht2 : 2 ≤ t := by omega
          have hk_lt_real : (k : ℝ) < (3 : ℝ) ^ (a + 1) * (2 : ℝ) ^ (t - a - 1) := by
            exact_mod_cast hk_lt
          have hk_pos : (0 : ℝ) < k := by exact_mod_cast hk
          have hlog_lt : Real.log (k : ℝ) <
              ((a : ℝ) + 1) * Real.log 3 + ((t : ℝ) - a - 1) * Real.log 2 := by
            have h1 := Real.log_lt_log hk_pos hk_lt_real
            rw [Real.log_mul (by positivity) (by positivity),
              Real.log_pow, Real.log_pow] at h1
            have hsub : ((t - a - 1 : ℕ) : ℝ) = (t : ℝ) - a - 1 := by
              rw [Nat.sub_sub, Nat.cast_sub (by omega), Nat.cast_add, Nat.cast_one]
              ring
            rw [Nat.cast_add, Nat.cast_one, hsub] at h1
            exact h1
          have ha1_nn : (0 : ℝ) ≤ (a : ℝ) + 1 := by positivity
          have hta1_nn : (0 : ℝ) ≤ (t : ℝ) - a - 1 := by
            have : (a : ℝ) + 1 ≤ t := by exact_mod_cast (by omega : a + 1 ≤ t)
            linarith
          have hlog_ub : Real.log (k : ℝ) < (7 / 10 : ℝ) * t + (4 / 10 : ℝ) * a + 4 / 10 := by
            have h3' := mul_lt_mul_of_pos_left log_three_lt_11_10 (by positivity : (0 : ℝ) < (a : ℝ) + 1)
            have h2' := mul_le_mul_of_nonneg_left log_two_lt_7_10.le hta1_nn
            calc
              Real.log (k : ℝ) < ((a : ℝ) + 1) * Real.log 3 + ((t : ℝ) - a - 1) * Real.log 2 := hlog_lt
              _ < ((a : ℝ) + 1) * (11 / 10) + ((t : ℝ) - a - 1) * (7 / 10) :=
                    add_lt_add_of_lt_of_le h3' h2'
              _ = (7 / 10 : ℝ) * t + (4 / 10 : ℝ) * a + 4 / 10 := by ring
          have ht_nn : (0 : ℝ) ≤ t := by positivity
          have hmul : (t : ℝ) * Real.log k ≤
              (t : ℝ) * ((7 / 10 : ℝ) * t + (4 / 10 : ℝ) * a + 4 / 10) :=
            mul_le_mul_of_nonneg_left hlog_ub.le ht_nn
          have ht2r : (2 : ℝ) ≤ t := by exact_mod_cast ht2
          have ht2_nn : (0 : ℝ) ≤ (t : ℝ) - 2 := by linarith
          have hid : (((2 : ℝ) * t + a) / 2) ^ 2 -
              (t : ℝ) * ((7 / 10 : ℝ) * t + (4 / 10 : ℝ) * a + 4 / 10) =
              (3 / 10 : ℝ) * t * (t - 2) + (1 / 5 : ℝ) * t + (3 / 5 : ℝ) * t * a +
                (1 / 4 : ℝ) * a ^ 2 := by ring
          have hrhs_nn : 0 ≤ (3 / 10 : ℝ) * t * (t - 2) + (1 / 5 : ℝ) * t +
              (3 / 5 : ℝ) * t * a + (1 / 4 : ℝ) * a ^ 2 := by positivity
          calc
            (t : ℝ) * Real.log k
                ≤ (t : ℝ) * ((7 / 10 : ℝ) * t + (4 / 10 : ℝ) * a + 4 / 10) := hmul
            _ ≤ (((2 : ℝ) * t + a) / 2) ^ 2 := by
                  rw [← sub_nonneg, hid]
                  exact hrhs_nn
      exact le_trans hsqrt_le hM_ge

private lemma solution_aux : type_of% @OMA.S_mo_157736.main := by
  refine ⟨fun k t hk ht => ⟨?_, ?_, ?_⟩, M_two, fun k l s t hk hl => M_mul_superadd hk hl⟩
  · by_cases hle : Real.log (k : ℝ) ≤ 2 * t
    · exact le_trans (min_le_left _ _) (lower_bound_sparse hk ht hle)
    · exact le_trans (min_le_right _ _) (lower_bound_dense hk ht (lt_of_not_ge hle))
  · intro hle
    exact lower_bound_sparse hk ht hle
  · exact le_min (M_le_self k t hk) (upper_bound_massart k t hk ht)

end OMA.P_mo_157736

theorem OMA.solution : type_of% @OMA.S_mo_157736.main := OMA.P_mo_157736.solution_aux

