import OMAStatements.S_mo_478459
import Mathlib

/-!
Generalise to walks starting at any x with consecutive steps of size at most K, and induct on T:
such a walk of length T+1 is a first step x to y (with y close to x) followed by a walk of length T
from y (Fin.cons / Fin.tail), so the counts satisfy the recursion defining count. Finally the
Lipschitz condition is equivalent to the consecutive-step bound (triangle inequality, induction on
the distance j - i).
-/

open OMA.S_mo_478459 in
theorem OMA.solution : type_of% @OMA.S_mo_478459.main := by
  intro T K N
  classical
  have H : ∀ (T : ℕ) (x : Position N),
      Nat.card {f : Fin (T + 1) → Position N // f 0 = x ∧
        ∀ i : Fin T, OMA.S_mo_478459.close K (f i.castSucc) (f i.succ)} =
        OMA.S_mo_478459.count K N T x := by
    intro T
    induction T with
    | zero =>
      intro x
      rw [OMA.S_mo_478459.count, Nat.card_eq_one_iff_exists]
      refine ⟨⟨fun _ => x, rfl, fun i => i.elim0⟩, fun y => Subtype.ext (funext fun i => ?_)⟩
      rw [Fin.fin_one_eq_zero i]
      exact y.2.1
    | succ T ih =>
      intro x
      have e : {f : Fin (T + 1 + 1) → Position N // f 0 = x ∧
          ∀ i : Fin (T + 1), OMA.S_mo_478459.close K (f i.castSucc) (f i.succ)} ≃
          Σ y : Position N, {g : Fin (T + 1) → Position N // OMA.S_mo_478459.close K x y ∧
            g 0 = y ∧ ∀ i : Fin T, OMA.S_mo_478459.close K (g i.castSucc) (g i.succ)} :=
        { toFun := fun f => ⟨f.1 (Fin.succ 0), Fin.tail f.1, by
              have h : OMA.S_mo_478459.close K (f.1 0) (f.1 (Fin.succ 0)) := f.2.2 0
              rw [f.2.1] at h
              exact h, rfl, fun i => f.2.2 i.succ⟩
          invFun := fun p => ⟨Fin.cons (α := fun _ => Position N) x p.2.1, by rw [Fin.cons_zero], fun i => by
              rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨j, rfl⟩
              · show OMA.S_mo_478459.close K (Fin.cons (α := fun _ => Position N) x p.2.1 0 : Position N)
                  (Fin.cons (α := fun _ => Position N) x p.2.1 (Fin.succ 0) : Position N)
                rw [Fin.cons_zero, Fin.cons_succ, p.2.2.2.1]
                exact p.2.2.1
              · show OMA.S_mo_478459.close K (Fin.cons (α := fun _ => Position N) x p.2.1 j.castSucc.succ : Position N)
                  (Fin.cons (α := fun _ => Position N) x p.2.1 j.succ.succ : Position N)
                rw [Fin.cons_succ, Fin.cons_succ]
                exact p.2.2.2.2 j⟩
          left_inv := fun f => Subtype.ext
            ((congrArg (fun z => (Fin.cons (α := fun _ => Position N) z (Fin.tail f.1) : Fin (T + 1 + 1) → Position N))
              f.2.1).symm.trans (Fin.cons_self_tail f.1))
          right_inv := by
            rintro ⟨y, g, hxy, rfl, hg⟩
            rfl }
      rw [Nat.card_congr e, Nat.card_sigma, OMA.S_mo_478459.count]
      refine Finset.sum_congr rfl (fun y _ => ?_)
      by_cases h : OMA.S_mo_478459.close K x y
      · rw [if_pos h, ← ih y]
        exact Nat.card_congr (Equiv.subtypeEquivRight (fun g => and_iff_right h))
      · rw [if_neg h]
        exact Nat.card_eq_zero.2 (Or.inl ⟨fun g => h g.2.1⟩)
  have L : ∀ f : Fin (T + 1) → Position N,
      (∀ i j : Fin (T + 1), |(f j : ℤ) - (f i : ℤ)| ≤ (K : ℤ) * |(j.val : ℤ) - (i.val : ℤ)|) ↔
        ∀ i : Fin T, OMA.S_mo_478459.close K (f i.castSucc) (f i.succ) := by
    intro f
    constructor
    · intro h i
      have h0 := h i.castSucc i.succ
      have h1 : |((i.succ.val : ℕ) : ℤ) - ((i.castSucc.val : ℕ) : ℤ)| = 1 := by
        show |((i.val + 1 : ℕ) : ℤ) - ((i.val : ℕ) : ℤ)| = 1
        rw [Nat.cast_succ, add_sub_cancel_left, abs_one]
      rw [h1, mul_one] at h0
      exact h0
    · intro h
      have step : ∀ d : ℕ, ∀ i j : Fin (T + 1), j.val = i.val + d →
          |(f j : ℤ) - (f i : ℤ)| ≤ (K : ℤ) * (d : ℤ) := by
        intro d
        induction d with
        | zero =>
          intro i j hij
          have hji : j = i := Fin.ext (by omega)
          subst hji
          simp
        | succ d ihd =>
          intro i j hij
          have hjl := j.isLt
          obtain ⟨k, hk⟩ : ∃ k : Fin T, k.succ = j :=
            ⟨⟨j.val - 1, by omega⟩, Fin.ext (by show j.val - 1 + 1 = j.val; omega)⟩
          subst hk
          have h1 : |(f k.succ : ℤ) - (f k.castSucc : ℤ)| ≤ (K : ℤ) := h k
          have h2 := ihd i k.castSucc (by
            have h3 : k.val + 1 = i.val + (d + 1) := hij
            show k.val = i.val + d
            omega)
          calc |(f k.succ : ℤ) - (f i : ℤ)|
              ≤ |(f k.succ : ℤ) - (f k.castSucc : ℤ)| + |(f k.castSucc : ℤ) - (f i : ℤ)| :=
                abs_sub_le _ _ _
            _ ≤ (K : ℤ) + (K : ℤ) * (d : ℤ) := add_le_add h1 h2
            _ = (K : ℤ) * ((d + 1 : ℕ) : ℤ) := by push_cast; ring
      intro i j
      rcases le_total i.val j.val with hle | hle
      · rw [abs_of_nonneg (show (0 : ℤ) ≤ (j.val : ℤ) - (i.val : ℤ) by omega)]
        have h4 := step (j.val - i.val) i j (by omega)
        rw [Nat.cast_sub hle] at h4
        exact h4
      · rw [abs_sub_comm (f j : ℤ), abs_of_nonpos (show (j.val : ℤ) - (i.val : ℤ) ≤ 0 by omega),
          neg_sub]
        have h4 := step (i.val - j.val) j i (by omega)
        rw [Nat.cast_sub hle] at h4
        exact h4
  rw [← H T (OMA.S_mo_478459.zeroPosition N)]
  exact Nat.card_congr (Equiv.subtypeEquivRight (fun f => and_congr_right (fun _ => L f)))
