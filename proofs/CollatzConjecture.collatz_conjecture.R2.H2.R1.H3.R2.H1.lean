import OMAReductions.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2

/-! Proof of `CollatzConjecture.collatz_conjecture.R2.H2.R1.H3.R2.H1`. -/

-- Credit: @Lexovian

private def affStep (p : ℕ × ℕ) : ℕ × ℕ :=
  if p.2 % 2 = 0 then (p.1 / 2, p.2 / 2) else (3 * p.1, 3 * p.2 + 1)

private lemma collatzStep_affine (a b q : ℕ) (ha : a % 2 = 0) :
    CollatzConjecture.collatzStep (a * q + b) =
      (affStep (a, b)).1 * q + (affStep (a, b)).2 := by
  have ha2 : a = 2 * (a / 2) := by omega
  unfold CollatzConjecture.collatzStep affStep
  by_cases hb : b % 2 = 0
  · have hb2 : b = 2 * (b / 2) := by omega
    have hev : Even (a * q + b) := by
      refine ⟨a / 2 * q + b / 2, ?_⟩
      calc
        a * q + b = (2 * (a / 2)) * q + 2 * (b / 2) := by rw [← ha2, ← hb2]
        _ = (a / 2 * q + b / 2) + (a / 2 * q + b / 2) := by ring
    rw [if_pos hev, if_pos hb]
    have hmul : a * q + b = 2 * (a / 2 * q + b / 2) := by
      calc
        a * q + b = (2 * (a / 2)) * q + 2 * (b / 2) := by rw [← ha2, ← hb2]
        _ = 2 * (a / 2 * q + b / 2) := by ring
    rw [hmul, Nat.mul_div_right _ (by decide : 0 < 2)]
  · have hodd : ¬ Even (a * q + b) := by
      rw [Nat.even_iff]
      have hmod : (a * q + b) % 2 = b % 2 := by
        rw [ha2, mul_assoc, Nat.mul_add_mod]
      omega
    rw [if_neg hodd, if_neg hb]
    dsimp only
    ring

private lemma collatzIter_affine (k a b q : ℕ)
    (h : ∀ i < k, (affStep^[i] (a, b)).1 % 2 = 0) :
    CollatzConjecture.collatzStep^[k] (a * q + b) =
      (affStep^[k] (a, b)).1 * q + (affStep^[k] (a, b)).2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    rw [ih (fun i hi => h i (Nat.lt_succ_of_lt hi))]
    exact collatzStep_affine _ _ q (h k (Nat.lt_succ_self k))

private def checkRes (r : ℕ) : Bool :=
  ((Finset.range 19).filter (fun i => (affStep^[i] (4096, r)).1 % 2 = 0)).card == 19 &&
  27 * 19 <= 44 * ((Finset.range 19).filter (fun i => (affStep^[i] (4096, r)).2 % 2 = 0)).card

private lemma all_30_ok :
    ([231, 383, 463, 615, 879, 935, 1019, 1087, 1231, 1435, 1647, 1703, 1787, 1823, 1855,
      2031, 2203, 2239, 2351, 2587, 2591, 2907, 2975, 3119, 3143, 3295, 3559, 3675, 3911,
      4063] : List ℕ).all checkRes = true := by
  decide

theorem OMA.solution :
    OMA.R_CollatzConjecture_collatz_conjecture_R2_H2_R1_H3_R2.H1 := by
  intro n hmem
  have hchk : checkRes (n % 4096) = true := List.all_eq_true.mp all_30_ok (n % 4096) hmem
  simp only [checkRes, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hchk
  rcases hchk with ⟨hevenCard, hineq⟩
  have hevenAll : ∀ i < 19, (affStep^[i] (4096, n % 4096)).1 % 2 = 0 := by
    have hsub : (Finset.range 19).filter (fun i => (affStep^[i] (4096, n % 4096)).1 % 2 = 0) =
        Finset.range 19 :=
      Finset.eq_of_subset_of_card_le (Finset.filter_subset _ _) (by rw [hevenCard, Finset.card_range])
    intro i hi
    have him : i ∈ (Finset.range 19).filter (fun i => (affStep^[i] (4096, n % 4096)).1 % 2 = 0) := by
      rw [hsub]
      exact Finset.mem_range.mpr hi
    exact (Finset.mem_filter.mp him).2
  refine ⟨19, by decide, by decide, ?_⟩
  have hfilt : (Finset.range 19).filter (fun i => CollatzConjecture.collatzStep^[i] n % 2 = 0) =
      (Finset.range 19).filter (fun i => (affStep^[i] (4096, n % 4096)).2 % 2 = 0) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range]
    constructor <;> rintro ⟨hi, hpar⟩ <;> refine ⟨hi, ?_⟩
    · have hiter := collatzIter_affine i 4096 (n % 4096) (n / 4096)
        (fun j hj => hevenAll j (lt_trans hj hi))
      rw [Nat.div_add_mod] at hiter
      rw [hiter] at hpar
      have ha2 : (affStep^[i] (4096, n % 4096)).1 =
          2 * ((affStep^[i] (4096, n % 4096)).1 / 2) := by
        have := hevenAll i hi
        omega
      rw [ha2, mul_assoc, Nat.mul_add_mod] at hpar
      exact hpar
    · have hiter := collatzIter_affine i 4096 (n % 4096) (n / 4096)
        (fun j hj => hevenAll j (lt_trans hj hi))
      rw [Nat.div_add_mod] at hiter
      rw [hiter]
      have ha2 : (affStep^[i] (4096, n % 4096)).1 =
          2 * ((affStep^[i] (4096, n % 4096)).1 / 2) := by
        have := hevenAll i hi
        omega
      rw [ha2, mul_assoc, Nat.mul_add_mod]
      exact hpar
  rw [hfilt]
  exact hineq
