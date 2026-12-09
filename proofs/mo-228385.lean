import OMAStatements.S_mo_228385
import Mathlib.Tactic

/-!
# Proof of OMA.S_mo_228385.main

Proves all four assertions for the finite-state discrete-time Markov chain sample path
`w : Fin n → Fin m` with initial law `p` and transition matrix `P`:
1. Every path weight `weight P n p w` is nonnegative.
2. Path weights sum to `1`.
3. The order-statistic distribution `pathProb p P (fun w => kth w j = i)` equals
   `rankMass p P (fun _ _ => true) j i`.
4. The coincidence probability `pathProb p P (fun w => w t = kth w j)` equals
   `∑ i : Fin m, rankMass p P (atState t i) j i`.

The proof identifies the dynamic program `threshold P C n p B r` with the exact total weight
of paths satisfying all time-wise mask constraints `B s (w s)` and having at least `r` visits
to `C`, relates `kth w j ≤ i` and `kth w j < i` to visit counts via `Tuple.monotone_sort`,
and subtracts inclusive and strict thresholds to obtain `rankMass`.
-/

namespace OMA.P_mo_228385

open OMA.S_mo_228385
open Finset

private def consEquiv (m n : ℕ) : (Fin m × (Fin n → Fin m)) ≃ (Fin (n + 1) → Fin m) where
  toFun p := Fin.cases p.1 p.2
  invFun w := (w 0, Fin.tail w)
  left_inv _ := Prod.ext rfl rfl
  right_inv _ := funext fun i => Fin.cases rfl (fun _ => rfl) i

private lemma weight_cons {m n : ℕ} (P : Fin m → Fin m → ℝ) (p : Fin m → ℝ)
    (x : Fin m) (w : Fin n → Fin m) :
    weight P (n + 1) p (consEquiv m n (x, w)) = p x * weight P n (P x) w :=
  rfl

private lemma visits_cons {m n : ℕ} (C : Fin m → Bool) (x : Fin m) (w : Fin n → Fin m) :
    visits C (consEquiv m n (x, w)) = (if C x then 1 else 0) + visits C w := by
  unfold visits
  rw [Fin.sum_univ_succ]
  rfl

private lemma weight_nonneg {m : ℕ} (P : Fin m → Fin m → ℝ)
    (hP : ∀ x y, 0 ≤ P x y) :
    ∀ (n : ℕ) (p : Fin m → ℝ), (∀ x, 0 ≤ p x) → ∀ w : Fin n → Fin m, 0 ≤ weight P n p w
  | 0, _, _, _ => by
    simp only [weight, zero_le_one]
  | n + 1, p, hp, w => by
    simp only [weight]
    exact mul_nonneg (hp (w 0)) (weight_nonneg P hP n (P (w 0)) (hP (w 0)) (Fin.tail w))

private lemma sum_weight_eq_one {m : ℕ} (P : Fin m → Fin m → ℝ)
    (hP1 : ∀ x, ∑ y, P x y = 1) :
    ∀ (n : ℕ) (p : Fin m → ℝ), (∑ x, p x = 1) → (∑ w : Fin n → Fin m, weight P n p w) = 1
  | 0, _, _ => by
    have hu : (Finset.univ : Finset (Fin 0 → Fin m)) = {default} := by
      ext w
      simp
    rw [hu, Finset.sum_singleton, weight]
  | n + 1, p, hp1 => by
    have hsum : (∑ w : Fin (n + 1) → Fin m, weight P (n + 1) p w) =
        ∑ q : Fin m × (Fin n → Fin m), weight P (n + 1) p (consEquiv m n q) :=
      (Fintype.sum_equiv (consEquiv m n)
        (fun q => weight P (n + 1) p (consEquiv m n q))
        (fun w => weight P (n + 1) p w) (fun _ => rfl)).symm
    rw [hsum, Fintype.sum_prod_type]
    simp only [weight_cons]
    calc
      ∑ x : Fin m, ∑ w : Fin n → Fin m, p x * weight P n (P x) w
        = ∑ x : Fin m, p x * ∑ w : Fin n → Fin m, weight P n (P x) w := by
          refine Finset.sum_congr rfl fun x _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ x : Fin m, p x * 1 := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [sum_weight_eq_one P hP1 n (P x) (hP1 x)]
      _ = 1 := by
          simpa using hp1

private lemma threshold_eq {m : ℕ} (P : Fin m → Fin m → ℝ) (C : Fin m → Bool) :
    ∀ (n : ℕ) (p : Fin m → ℝ) (B : Fin n → Fin m → Bool) (r : ℕ),
      threshold P C n p B r =
        ∑ w : Fin n → Fin m,
          if (∀ s : Fin n, B s (w s) = true) ∧ r ≤ visits C w then weight P n p w else 0
  | 0, p, B, r => by
    have hu : (Finset.univ : Finset (Fin 0 → Fin m)) = {default} := by
      ext w
      simp
    rw [hu, Finset.sum_singleton]
    have hvis : visits C (default : Fin 0 → Fin m) = 0 := by simp [visits]
    have hfor : ∀ s : Fin 0, B s ((default : Fin 0 → Fin m) s) = true := fun s => Fin.elim0 s
    simp only [threshold, weight, hvis, hfor, implies_true, true_and, Nat.le_zero]
  | n + 1, p, B, r => by
    classical
    have hsum : (∑ w : Fin (n + 1) → Fin m,
        if (∀ s : Fin (n + 1), B s (w s) = true) ∧ r ≤ visits C w then weight P (n + 1) p w else 0) =
        ∑ q : Fin m × (Fin n → Fin m),
          if (∀ s : Fin (n + 1), B s (consEquiv m n q s) = true) ∧ r ≤ visits C (consEquiv m n q)
          then weight P (n + 1) p (consEquiv m n q) else 0 :=
      (Fintype.sum_equiv (consEquiv m n)
        (fun q => if (∀ s : Fin (n + 1), B s (consEquiv m n q s) = true) ∧
            r ≤ visits C (consEquiv m n q)
          then weight P (n + 1) p (consEquiv m n q) else 0)
        (fun w => if (∀ s : Fin (n + 1), B s (w s) = true) ∧ r ≤ visits C w
          then weight P (n + 1) p w else 0)
        (fun _ => rfl)).symm
    rw [hsum, Fintype.sum_prod_type, threshold]
    refine Finset.sum_congr rfl fun x _ => ?_
    by_cases hx : B 0 x = true
    · simp only [hx, ↓reduceIte]
      rw [threshold_eq P C n (P x) (Fin.tail B) (r - if C x then 1 else 0), Finset.mul_sum]
      refine Finset.sum_congr rfl fun w _ => ?_
      have hB : (∀ s : Fin (n + 1), B s (consEquiv m n (x, w) s) = true) ↔
          (∀ s : Fin n, Fin.tail B s (w s) = true) := by
        rw [Fin.forall_fin_succ]
        simp [consEquiv, hx, Fin.tail]
      have hvis : r ≤ visits C (consEquiv m n (x, w)) ↔
          r - (if C x then 1 else 0) ≤ visits C w := by
        rw [visits_cons]
        by_cases hCx : C x = true
        · simp [hCx]; omega
        · simp [hCx]
      simp only [weight_cons, hB, hvis]
      split_ifs <;> ring
    · have hfalse : B 0 x = false := Bool.eq_false_iff.mpr hx
      simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
      symm
      refine Finset.sum_eq_zero fun w _ => ?_
      have hnot : ¬ ((∀ s : Fin (n + 1), B s (consEquiv m n (x, w) s) = true) ∧
          r ≤ visits C (consEquiv m n (x, w))) := by
        rintro ⟨hall, _⟩
        have h0 := hall 0
        simp [consEquiv] at h0
        exact hx h0
      simp only [hnot, ↓reduceIte]

private lemma card_filter_lt_eq {n : ℕ} (j : Fin n) :
    (Finset.univ.filter fun k : Fin n => k < j).card = j.val := by
  let e : Fin j.val ≃ {k : Fin n // k < j} :=
    { toFun := fun i => ⟨⟨i.val, lt_trans i.isLt j.isLt⟩, i.isLt⟩
      invFun := fun k => ⟨k.1.val, k.2⟩
      left_inv := fun i => by ext; rfl
      right_inv := fun k => by ext; rfl }
  calc
    (Finset.univ.filter fun k : Fin n => k < j).card
      = Fintype.card {k : Fin n // k < j} := (Fintype.card_subtype _).symm
    _ = Fintype.card (Fin j.val) := (Fintype.card_congr e).symm
    _ = j.val := Fintype.card_fin j.val

private lemma monotone_downward_iff_card {m n : ℕ} (v : Fin n → Fin m) (hv : Monotone v)
    (Q : Fin m → Prop) [DecidablePred Q]
    (hQ : ∀ {a b : Fin m}, a ≤ b → Q b → Q a) (j : Fin n) :
    Q (v j) ↔ j.val + 1 ≤ (Finset.univ.filter fun k : Fin n => Q (v k)).card := by
  constructor
  · intro hQj
    have hsub : Finset.univ.filter (fun k : Fin n => k ≤ j) ⊆
        Finset.univ.filter (fun k : Fin n => Q (v k)) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      exact ⟨hk.1, hQ (hv hk.2) hQj⟩
    have hcard_le : (Finset.univ.filter fun k : Fin n => k ≤ j).card = j.val + 1 := by
      have hins : Finset.univ.filter (fun k : Fin n => k ≤ j) =
          insert j (Finset.univ.filter fun k : Fin n => k < j) := by
        ext k
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        exact ⟨fun h => (lt_or_eq_of_le h).symm, fun h => h.elim (fun he => he ▸ le_rfl) le_of_lt⟩
      have hnotin : j ∉ Finset.univ.filter (fun k : Fin n => k < j) := by
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, lt_self_iff_false,
          not_false_eq_true]
      rw [hins, Finset.card_insert_of_notMem hnotin, card_filter_lt_eq]
    calc
      j.val + 1 = (Finset.univ.filter fun k : Fin n => k ≤ j).card := hcard_le.symm
      _ ≤ (Finset.univ.filter fun k : Fin n => Q (v k)).card := Finset.card_le_card hsub
  · intro hle
    by_contra hnQ
    have hsub : Finset.univ.filter (fun k : Fin n => Q (v k)) ⊆
        Finset.univ.filter (fun k : Fin n => k < j) := by
      intro k hk
      rw [Finset.mem_filter] at hk ⊢
      refine ⟨hk.1, ?_⟩
      by_contra hnotlt
      exact hnQ (hQ (hv (not_lt.mp hnotlt)) hk.2)
    have hcard := Finset.card_le_card hsub
    rw [card_filter_lt_eq] at hcard
    omega

private lemma visits_sort_eq {m n : ℕ} (C : Fin m → Bool) (w : Fin n → Fin m) :
    visits C w = (Finset.univ.filter fun k : Fin n => C (w (Tuple.sort w k)) = true).card := by
  unfold visits
  have hperm := (Fintype.sum_equiv (Tuple.sort w)
    (fun k => if C (w (Tuple.sort w k)) then 1 else 0)
    (fun k => if C (w k) then 1 else 0) (fun _ => rfl)).symm
  rw [hperm, Finset.card_filter]

private lemma kth_le_iff {m n : ℕ} (w : Fin n → Fin m) (j : Fin n) (i : Fin m) :
    kth w j ≤ i ↔ j.val + 1 ≤ visits (fun x => decide (x ≤ i)) w := by
  rw [visits_sort_eq]
  have hv : Monotone (w ∘ Tuple.sort w) := Tuple.monotone_sort w
  have h := monotone_downward_iff_card (w ∘ Tuple.sort w) hv (fun x => x ≤ i)
    (fun hab hbi => le_trans hab hbi) j
  simpa [kth, Function.comp_apply] using h

private lemma kth_lt_iff {m n : ℕ} (w : Fin n → Fin m) (j : Fin n) (i : Fin m) :
    kth w j < i ↔ j.val + 1 ≤ visits (fun x => decide (x < i)) w := by
  rw [visits_sort_eq]
  have hv : Monotone (w ∘ Tuple.sort w) := Tuple.monotone_sort w
  have h := monotone_downward_iff_card (w ∘ Tuple.sort w) hv (fun x => x < i)
    (fun hab hbi => lt_of_le_of_lt hab hbi) j
  simpa [kth, Function.comp_apply] using h

private lemma rankMass_eq {m n : ℕ} (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ)
    (B : Fin n → Fin m → Bool) (j : Fin n) (i : Fin m) :
    rankMass p P B j i =
      ∑ w : Fin n → Fin m,
        if (∀ s : Fin n, B s (w s) = true) ∧ kth w j = i then weight P n p w else 0 := by
  classical
  unfold rankMass
  rw [threshold_eq, threshold_eq, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [← kth_le_iff, ← kth_lt_iff]
  by_cases hB : ∀ s : Fin n, B s (w s) = true
  · simp only [hB]
    rcases lt_trichotomy (kth w j) i with hlt | heq | hgt
    · have hle : kth w j ≤ i := le_of_lt hlt
      have hne : kth w j ≠ i := ne_of_lt hlt
      simp [hlt, hle, hne]
    · subst heq
      simp
    · have hnle : ¬ kth w j ≤ i := not_le.mpr hgt
      have hnlt : ¬ kth w j < i := not_lt.mpr (le_of_lt hgt)
      have hne : kth w j ≠ i := ne_of_gt hgt
      simp [hnle, hnlt, hne]
  · simp [hB]

theorem main : ∀ (m n : ℕ) (p : Fin m → ℝ) (P : Fin m → Fin m → ℝ),
    (∀ x, 0 ≤ p x) → (∑ x, p x = 1) →
    (∀ x y, 0 ≤ P x y) → (∀ x, ∑ y, P x y = 1) → ∀ (j t : Fin n),
    (∀ w : Fin n → Fin m, 0 ≤ weight P n p w) ∧
    (∑ w : Fin n → Fin m, weight P n p w) = 1 ∧
    (∀ i : Fin m, pathProb p P (fun w => kth w j = i) =
      rankMass p P (fun _ _ => true) j i) ∧
    (pathProb p P (fun w => w t = kth w j) =
      ∑ i : Fin m, rankMass p P (atState t i) j i) := by
  intro m n p P hp hp1 hP hP1 j t
  refine ⟨weight_nonneg P hP n p hp, sum_weight_eq_one P hP1 n p hp1, ?_, ?_⟩
  · intro i
    rw [rankMass_eq]
    unfold pathProb
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [true_and, implies_true]
  · simp_rw [rankMass_eq]
    rw [Finset.sum_comm]
    unfold pathProb
    refine Finset.sum_congr rfl fun w _ => ?_
    have hat : ∀ i : Fin m, (∀ s : Fin n, atState t i s (w s) = true) ↔ w t = i := by
      intro i
      constructor
      · intro hall
        have ht := hall t
        simp only [atState, ne_eq, not_true_eq_false, false_or, decide_eq_true_eq] at ht
        exact ht
      · intro hwt s
        simp only [atState, decide_eq_true_eq]
        by_cases hst : s = t
        · right; rw [hst, hwt]
        · left; exact hst
    have hterm : (∑ i : Fin m,
        if (∀ s : Fin n, atState t i s (w s) = true) ∧ kth w j = i
        then weight P n p w else 0) =
        ∑ i : Fin m, if w t = i ∧ kth w j = i then weight P n p w else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [hat i]
    rw [hterm]
    by_cases hw : w t = kth w j
    · have heq : (∑ i : Fin m, if w t = i ∧ kth w j = i then weight P n p w else 0) =
          ∑ i : Fin m, if kth w j = i then weight P n p w else 0 := by
        refine Finset.sum_congr rfl fun i _ => ?_
        by_cases hi : kth w j = i
        · simp [hw, hi]
        · simp [hi]
      rw [heq, Finset.sum_ite_eq]
      simp [hw]
    · have hzero : (∑ i : Fin m, if w t = i ∧ kth w j = i then weight P n p w else 0) = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hnot : ¬ (w t = i ∧ kth w j = i) := fun ⟨h1, h2⟩ => hw (h1.trans h2.symm)
        simp [hnot]
      rw [hzero]
      simp [hw]

end OMA.P_mo_228385

theorem OMA.solution : type_of% @OMA.S_mo_228385.main :=
  OMA.P_mo_228385.main
