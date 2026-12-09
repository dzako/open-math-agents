import OMAStatements.S_mo_392038

/-!
mo-392038 (pending statement): a size-biased coupling for the number of colliding pairs.

Route. Overwriting one ball's bin: `p j · E[h(x with xᵢ := j)] = E[1{xᵢ = j} h(x)]` (`sum_update`, sum over
`xᵢ` first). Twice (`i₁ ≠ i₂`): `p j² · E[g(forcePair x e j)] = E[1{x_{i₁} = x_{i₂} = j} g(x)]`
(`sum_force`). Summing over pairs and bins gives the size-bias identity
`E[C f(C)] = ∑_e ∑_j p j² E[f(C ∘ forcePair e j)]` (`size_bias_raw`), with `f = 1` the mean
`E C = (number of pairs) · ∑ p j²` (`mean_eq`), and forcing two balls changes `C` by at most `2b` (`count_force_sub`).
Then `Var C = ∑_e ∑_j p j² E[C ∘ force - C] ≤ 4 b E C` and Chebyshev.
-/

namespace Coll392038

open OMA.S_mo_392038

/-- Masses are nonnegative. -/
theorem mass_nonneg {b n : ℕ} (p : Fin n → ℝ) (hp : ∀ j, 0 ≤ p j) (x : Assignment b n) :
    0 ≤ mass p x := by
  unfold OMA.S_mo_392038.mass
  exact Finset.prod_nonneg fun i _ => hp _

/-- Total mass one. -/
theorem sum_mass {b n : ℕ} (p : Fin n → ℝ) (hp1 : ∑ j, p j = 1) :
    ∑ x : Assignment b n, mass p x = 1 := by
  classical
  unfold mass
  rw [← Fintype.prod_sum (fun (_ : Fin b) (j : Fin n) => p j)]
  simp [hp1]

/-- Overwriting one coordinate: `p j · E[h(x with xᵢ := j)] = E[1{xᵢ = j} h(x)]`. -/
theorem sum_update {b n : ℕ} (p : Fin n → ℝ) (hp1 : ∑ j, p j = 1) (i : Fin b) (j : Fin n)
    (h : Assignment b n → ℝ) :
    p j * ∑ x : Assignment b n, mass p x * h (Function.update x i j) =
      ∑ x : Assignment b n, mass p x * (if x i = j then h x else 0) := by
  classical
  let Y := {y : Assignment b n // y i = j}
  have fixed (y : Y) : Function.update y.val i j = y.val := by
    exact (congrArg (Function.update y.val i) y.property).symm.trans
      (Function.update_eq_self i y.val)
  let e : Assignment b n ≃ Fin n × Y :=
    { toFun := fun x => (x i, ⟨Function.update x i j, by simp⟩)
      invFun := fun z => Function.update z.2.val i z.1
      left_inv := by
        intro x
        simp
      right_inv := by
        rintro ⟨a, y⟩
        apply Prod.ext
        · simp
        · apply Subtype.ext
          simpa using fixed y }
  have split (f : Assignment b n → ℝ) :
      (∑ x, f x) = ∑ y : Y, ∑ a : Fin n, f (Function.update y.val i a) := by
    calc
      (∑ x, f x) = ∑ z : Fin n × Y, f (e.symm z) := by
        apply Fintype.sum_equiv e
        intro x
        simp
      _ = ∑ y : Y, ∑ a : Fin n, f (Function.update y.val i a) := by
        rw [Fintype.sum_prod_type, Finset.sum_comm]
        rfl
  let M (y : Y) : ℝ := ∏ k ∈ Finset.univ.erase i, p (y.val k)
  have mass_upd (y : Y) (a : Fin n) :
      mass p (Function.update y.val i a) = p a * M y := by
    unfold mass
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
    simp only [Function.update_self]
    congr 1
    apply Finset.prod_congr rfl
    intro k hk
    rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
  rw [split (fun x => mass p x * h (Function.update x i j)),
    split (fun x => mass p x * (if x i = j then h x else 0))]
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y hy
  simp only [mass_upd, Function.update_idem, fixed, Function.update_self]
  simp_rw [mul_assoc]
  rw [← Finset.sum_mul, hp1, one_mul]
  simp only [mul_ite, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, if_true,
    fixed]

/-- Overwriting both balls of a pair. -/
theorem sum_force {b n : ℕ} (p : Fin n → ℝ) (hp1 : ∑ j, p j = 1) (e : BallPair b) (j : Fin n)
    (g : Assignment b n → ℝ) :
    p j ^ 2 * ∑ x : Assignment b n, mass p x * g (forcePair x e j) =
      ∑ x : Assignment b n, mass p x * (if x e.1.1 = j ∧ x e.1.2 = j then g x else 0) := by
  have hne : e.1.1 ≠ e.1.2 := ne_of_lt e.2
  have hfirst := sum_update p hp1 e.1.1 j
    (fun y => g (Function.update y e.1.2 j))
  have hsecond := sum_update p hp1 e.1.2 j
    (fun y => if y e.1.1 = j then g y else 0)
  calc
    p j ^ 2 * ∑ x : Assignment b n, mass p x * g (forcePair x e j) =
        p j * (p j * ∑ x : Assignment b n, mass p x * g (forcePair x e j)) := by
      ring
    _ = p j * ∑ x : Assignment b n,
        mass p x * (if x e.1.1 = j then g (Function.update x e.1.2 j) else 0) := by
      exact congrArg (fun t : ℝ => p j * t) hfirst
    _ = ∑ x : Assignment b n,
        mass p x * (if x e.1.2 = j then (if x e.1.1 = j then g x else 0) else 0) := by
      simpa only [Function.update_of_ne hne] using hsecond
    _ = ∑ x : Assignment b n,
        mass p x * (if x e.1.1 = j ∧ x e.1.2 = j then g x else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      by_cases h₁ : x e.1.1 = j <;> by_cases h₂ : x e.1.2 = j <;> simp [h₁, h₂]

/-- The size-bias identity before normalisation. -/
theorem size_bias_raw {b n : ℕ} (p : Fin n → ℝ) (hp1 : ∑ j, p j = 1) (f : ℝ → ℝ) :
    ∑ x : Assignment b n, mass p x * count x * f (count x) =
      ∑ x : Assignment b n, ∑ e : BallPair b, ∑ j,
        mass p x * p j ^ 2 * f (count (forcePair x e j)) := by
  classical
  have hind (x : Assignment b n) (e : BallPair b) :
      (if x e.1.1 = x e.1.2 then f (count x) else 0) =
        ∑ j : Fin n, if x e.1.1 = j ∧ x e.1.2 = j then f (count x) else 0 := by
    symm
    rw [Finset.sum_eq_single (x e.1.1)]
    · by_cases h : x e.1.1 = x e.1.2 <;> simp [h, eq_comm]
    · intro j hj hne
      have hne' : x e.1.1 ≠ j := Ne.symm hne
      simp [hne']
    · simp
  calc
    (∑ x : Assignment b n, mass p x * count x * f (count x)) =
        ∑ x : Assignment b n, ∑ e : BallPair b,
          mass p x * (if x e.1.1 = x e.1.2 then f (count x) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      change mass p x * (∑ e : BallPair b,
        if x e.1.1 = x e.1.2 then (1 : ℝ) else 0) * f (count x) = _
      rw [Finset.mul_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro e he
      by_cases h : x e.1.1 = x e.1.2 <;> simp [h]
    _ = ∑ x : Assignment b n, ∑ e : BallPair b, ∑ j : Fin n,
          mass p x * (if x e.1.1 = j ∧ x e.1.2 = j then f (count x) else 0) := by
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro e he
      rw [hind x e, Finset.mul_sum]
    _ = ∑ e : BallPair b, ∑ j : Fin n, ∑ x : Assignment b n,
          mass p x * (if x e.1.1 = j ∧ x e.1.2 = j then f (count x) else 0) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_comm]
    _ = ∑ e : BallPair b, ∑ j : Fin n,
          p j ^ 2 * ∑ x : Assignment b n, mass p x * f (count (forcePair x e j)) := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro j hj
      exact (sum_force p hp1 e j (fun y => f (count y))).symm
    _ = ∑ e : BallPair b, ∑ j : Fin n, ∑ x : Assignment b n,
          mass p x * p j ^ 2 * f (count (forcePair x e j)) := by
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro j hj
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      ring
    _ = ∑ x : Assignment b n, ∑ e : BallPair b, ∑ j,
          mass p x * p j ^ 2 * f (count (forcePair x e j)) := by
      symm
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_comm]

/-- The mean number of colliding pairs. -/
theorem mean_eq {b n : ℕ} (p : Fin n → ℝ) (hp1 : ∑ j, p j = 1) :
    mean (b := b) p = (Fintype.card (BallPair b) : ℝ) * ∑ j, p j ^ 2 := by
  classical
  have h := size_bias_raw (b := b) p hp1 (fun _ => 1)
  simp only [mul_one] at h
  calc
    mean (b := b) p =
        ∑ x : Assignment b n, ∑ e : BallPair b, ∑ j, mass p x * p j ^ 2 := h
    _ = ∑ e : BallPair b, ∑ j : Fin n, ∑ x : Assignment b n,
        mass p x * p j ^ 2 := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro e he
      rw [Finset.sum_comm]
    _ = (Fintype.card (BallPair b) : ℝ) * ∑ j, p j ^ 2 := by
      simp_rw [← Finset.sum_mul, sum_mass p hp1, one_mul]
      simp [nsmul_eq_mul]

namespace CodexW56097

lemma fst_bound {b : ℕ} (i : Fin b) :
    (∑ a : BallPair b, if a.1.1 = i then (1 : ℝ) else 0) ≤ b := by
  classical
  have hc : (Finset.univ.filter (fun a : BallPair b => a.1.1 = i)).card ≤ b := by
    calc
      _ ≤ (Finset.univ : Finset (Fin b)).card := by
        apply Finset.card_le_card_of_injOn (fun a : BallPair b => a.1.2)
        · intro a ha
          exact Finset.mem_univ _
        · intro a ha c hc he
          apply Subtype.ext
          apply Prod.ext
          · exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm
          · exact he
      _ = b := by simp
  rw [Finset.sum_boole]
  exact_mod_cast hc

lemma snd_bound {b : ℕ} (i : Fin b) :
    (∑ a : BallPair b, if a.1.2 = i then (1 : ℝ) else 0) ≤ b := by
  classical
  have hc : (Finset.univ.filter (fun a : BallPair b => a.1.2 = i)).card ≤ b := by
    calc
      _ ≤ (Finset.univ : Finset (Fin b)).card := by
        apply Finset.card_le_card_of_injOn (fun a : BallPair b => a.1.1)
        · intro a ha
          exact Finset.mem_univ _
        · intro a ha c hc he
          apply Subtype.ext
          apply Prod.ext
          · exact he
          · exact (Finset.mem_filter.mp ha).2.trans (Finset.mem_filter.mp hc).2.symm
      _ = b := by simp
  rw [Finset.sum_boole]
  exact_mod_cast hc

end CodexW56097

/-- Forcing two balls into one bin changes the collision count by at most `4b`. -/
theorem count_force_sub {b n : ℕ} (x : Assignment b n) (e : BallPair b) (j : Fin n) :
    |count (forcePair x e j) - count x| ≤ 4 * b := by
  classical
  have ht (a : BallPair b) :
      |(if forcePair x e j a.1.1 = forcePair x e j a.1.2 then (1 : ℝ) else 0) -
        (if x a.1.1 = x a.1.2 then 1 else 0)| ≤
      (if a.1.1 = e.1.1 then 1 else 0) + (if a.1.2 = e.1.1 then 1 else 0) +
      (if a.1.1 = e.1.2 then 1 else 0) + (if a.1.2 = e.1.2 then 1 else 0) := by
    have hu :
        |(if forcePair x e j a.1.1 = forcePair x e j a.1.2 then (1 : ℝ) else 0) -
          (if x a.1.1 = x a.1.2 then 1 else 0)| ≤ 1 := by
      split_ifs <;> norm_num
    by_cases h₁ : a.1.1 = e.1.1
    · split_ifs <;> norm_num at * <;> linarith
    by_cases h₂ : a.1.2 = e.1.1
    · split_ifs <;> norm_num at * <;> linarith
    by_cases h₃ : a.1.1 = e.1.2
    · split_ifs <;> norm_num at * <;> linarith
    by_cases h₄ : a.1.2 = e.1.2
    · split_ifs <;> norm_num at * <;> linarith
    · simp [forcePair, Function.update_apply, h₁, h₂, h₃, h₄]
  unfold count
  rw [← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ a : BallPair b,
        |(if forcePair x e j a.1.1 = forcePair x e j a.1.2 then (1 : ℝ) else 0) -
          (if x a.1.1 = x a.1.2 then 1 else 0)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ a : BallPair b,
        ((if a.1.1 = e.1.1 then (1 : ℝ) else 0) +
          (if a.1.2 = e.1.1 then 1 else 0) +
          (if a.1.1 = e.1.2 then 1 else 0) +
          (if a.1.2 = e.1.2 then 1 else 0)) :=
      Finset.sum_le_sum (fun a _ => ht a)
    _ ≤ 4 * b := by
      simp only [Finset.sum_add_distrib]
      have h₁ := CodexW56097.fst_bound e.1.1
      have h₂ := CodexW56097.snd_bound e.1.1
      have h₃ := CodexW56097.fst_bound e.1.2
      have h₄ := CodexW56097.snd_bound e.1.2
      linarith

end Coll392038

open OMA.S_mo_392038 Coll392038 in
theorem OMA.solution : type_of% @OMA.S_mo_392038.main := by
  classical
  intro b n p hp hp1
  have hw (x : Assignment b n) (a : ℝ) :
      (∑ e : BallPair b, ∑ j, mass p x * p j ^ 2 * a) =
        mass p x * mean (b := b) p * a := by
    calc
      _ = ∑ _e : BallPair b, mass p x * (∑ j, p j ^ 2) * a := by
        simp only [Finset.mul_sum, Finset.sum_mul]
      _ = (Fintype.card (BallPair b) : ℝ) *
          (mass p x * (∑ j, p j ^ 2) * a) := by simp
      _ = _ := by rw [mean_eq p hp1]; ring
  have ht : (∑ x : Assignment b n, ∑ e : BallPair b, ∑ j,
      mass p x * p j ^ 2) = mean (b := b) p := by
    calc
      _ = ∑ x : Assignment b n, mass p x * mean (b := b) p := by
        apply Finset.sum_congr rfl
        intro x hx
        simpa using hw x 1
      _ = _ := by rw [← Finset.sum_mul, sum_mass p hp1, one_mul]
  have hb : (∑ x : Assignment b n, ∑ e : BallPair b, ∑ j,
      mass p x * p j ^ 2 * count x) = mean (b := b) p ^ 2 := by
    calc
      _ = ∑ x : Assignment b n, mean (b := b) p * (mass p x * count x) := by
        apply Finset.sum_congr rfl
        intro x hx
        rw [hw]
        ring
      _ = _ := by rw [← Finset.mul_sum]; change mean p * mean p = mean p ^ 2; ring
  constructor
  · intro hm
    have hm0 : mean (b := b) p ≠ 0 := ne_of_gt hm
    refine ⟨?_, ?_, ?_⟩
    · intro x
      simp only [couplingMass, ← Finset.sum_div]
      have hx := hw x 1
      simp only [mul_one] at hx
      rw [hx]
      exact mul_div_cancel_right₀ _ hm0
    · intro f
      rw [size_bias_raw p hp1 f]
      simp only [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x hx
      apply Finset.sum_congr rfl
      intro e he
      apply Finset.sum_congr rfl
      intro j hj
      dsimp only [couplingMass]
      field_simp
    · exact count_force_sub
  · intro t htpos
    have hv : (∑ x : Assignment b n,
        mass p x * (count x - mean (b := b) p) ^ 2) =
        ∑ x : Assignment b n, ∑ e : BallPair b, ∑ j,
          mass p x * p j ^ 2 * (count (forcePair x e j) - count x) := by
      have hs := size_bias_raw (b := b) p hp1 (fun z => z)
      calc
        _ = (∑ x : Assignment b n, mass p x * count x * count x) -
            2 * mean (b := b) p * (∑ x : Assignment b n, mass p x * count x) +
            mean (b := b) p ^ 2 * (∑ x : Assignment b n, mass p x) := by
          simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
          apply Finset.sum_congr rfl
          intro x hx
          ring
        _ = (∑ x : Assignment b n, mass p x * count x * count x) -
            mean (b := b) p ^ 2 := by
          rw [sum_mass p hp1]
          change _ - 2 * mean p * mean p + mean p ^ 2 * 1 = _
          ring
        _ = _ := by
          rw [hs, ← hb]
          simp only [mul_sub, Finset.sum_sub_distrib]
    have hvle : (∑ x : Assignment b n,
        mass p x * (count x - mean (b := b) p) ^ 2) ≤
        4 * b * mean (b := b) p := by
      rw [hv]
      calc
        _ ≤ ∑ x : Assignment b n, ∑ e : BallPair b, ∑ j,
            mass p x * p j ^ 2 * (4 * b) := by
          apply Finset.sum_le_sum
          intro x hx
          apply Finset.sum_le_sum
          intro e he
          apply Finset.sum_le_sum
          intro j hj
          apply mul_le_mul_of_nonneg_left
          · exact le_trans (le_abs_self _) (count_force_sub x e j)
          · exact mul_nonneg (mass_nonneg p hp x) (sq_nonneg _)
        _ = _ := by
          simp only [← Finset.sum_mul]
          rw [ht]
          ring
    have ht2 : 0 < t ^ 2 := sq_pos_of_pos htpos
    calc
      deviationMass (b := b) p t ≤
          ∑ x : Assignment b n, mass p x * (count x - mean (b := b) p) ^ 2 / t ^ 2 := by
        apply Finset.sum_le_sum
        intro x hx
        split_ifs with h
        · apply (le_div_iff₀ ht2).2
          have hs : t ^ 2 ≤ (count x - mean (b := b) p) ^ 2 := by
            nlinarith [sq_abs (count x - mean (b := b) p)]
          exact mul_le_mul_of_nonneg_left hs (mass_nonneg p hp x)
        · exact div_nonneg (mul_nonneg (mass_nonneg p hp x) (sq_nonneg _)) ht2.le
      _ = (∑ x : Assignment b n, mass p x * (count x - mean (b := b) p) ^ 2) / t ^ 2 :=
        (Finset.sum_div _ _ _).symm
      _ ≤ _ := div_le_div_of_nonneg_right hvle ht2.le

