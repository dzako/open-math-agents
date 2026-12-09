import OMAStatements.S_mo_514921

open scoped BigOperators

namespace BlindGame

def optimalAlice : AlicePlan where
  first := true
  next := fun _ first second => first && !(second == some false)

def optimalBob : BobPlan where
  first := fun _ => false
  next := fun first _ second third =>
    match first with
    | none => !second && !(third == some true)
    | some true => !second && (third == some false)
    | some false => !second || !(third == some true)

theorem vodka_minimum (b : BobPlan) : -2 ≤ vodkaFirst optimalAlice b := by
  cases h : b.first (some true) with
  | false =>
    cases h₁ : b.next (some true) false true (some false) <;>
      cases h₂ : b.next (some true) false false (some true) <;>
      cases h₃ : b.next (some true) false false (some false) <;>
      simp [vodkaFirst, play, optimalAlice, publicDraw, h, passValue, payoff, h₁, h₂, h₃]
  | true =>
    cases h₁ : b.next (some true) true true (some false) <;>
      cases h₂ : b.next (some true) true false none <;>
      simp [vodkaFirst, play, optimalAlice, publicDraw, h, passValue, payoff, h₁, h₂]

theorem tequila_minimum (b : BobPlan) : 1 ≤ tequilaFirst optimalAlice b := by
  cases h : b.first (some false) with
  | false =>
    cases h₁ : b.next (some false) false true none <;>
      cases h₂ : b.next (some false) false false none <;>
      simp [tequilaFirst, play, optimalAlice, publicDraw, h, passValue, payoff, h₁, h₂]
  | true =>
    cases h₁ : b.next (some false) true true none <;>
      cases h₂ : b.next (some false) true false none <;>
      simp [tequilaFirst, play, optimalAlice, publicDraw, h, passValue, payoff, h₁, h₂]

theorem alice_guarantee (b : BobPlan) : -1 ≤ payoffSum optimalAlice b := by
  unfold payoffSum
  have h₁ := vodka_minimum b
  have h₂ := tequila_minimum b
  omega

theorem bob_guarantee (a : AlicePlan) : payoffSum a optimalBob ≤ -1 := by
  obtain ⟨first,next⟩ := a
  cases first with
  | false =>
    cases h₁ : next false true none <;>
      cases h₂ : next false false none <;>
      simp [payoffSum, vodkaFirst, tequilaFirst, play, publicDraw, passValue, payoff,
        optimalBob, h₁, h₂]
  | true =>
    cases h₁ : next true true none <;>
      cases h₂ : next true false none <;>
      simp [payoffSum, vodkaFirst, tequilaFirst, play, publicDraw, passValue, payoff,
        optimalBob, h₁, h₂]


theorem balanced_draw_score {ι : Type*} [Fintype ι] (pass draws : ι → Bool)
    (balanced : ∑ i, drinkSign (draws i) = 0) :
    (∑ i, (if pass i then 0 else drinkSign (draws i))) =
      ∑ i, passValue (pass i) (draws i) := by
  have point (i : ι) : (if pass i then 0 else drinkSign (draws i)) =
      drinkSign (draws i) + passValue (pass i) (draws i) := by
    cases hp : pass i <;> cases hd : draws i <;> decide
  simp_rw [point, Finset.sum_add_distrib, balanced, zero_add]


theorem mean_alice (b : BobPlan) : -(1/6:ℝ) ≤ meanPayoff optimalAlice b := by
  have floor : (-1:ℝ) ≤ (payoffSum optimalAlice b : ℝ) := by
    exact_mod_cast alice_guarantee b
  unfold meanPayoff
  linarith

theorem mean_bob (a : AlicePlan) : meanPayoff a optimalBob ≤ -(1/6:ℝ) := by
  have cap : (payoffSum a optimalBob : ℝ) ≤ -1 := by exact_mod_cast bob_guarantee a
  unfold meanPayoff
  linarith

theorem mean_mixture_lower {ι : Type*} [Fintype ι] (weights : ι → ℝ) (plans : ι → BobPlan)
    (nonnegative : ∀ i, 0 ≤ weights i) (unit : ∑ i, weights i = 1) :
    -(1/6:ℝ) ≤ ∑ i, weights i * meanPayoff optimalAlice (plans i) := by
  calc
    -(1/6:ℝ) = ∑ i, weights i * (-(1/6:ℝ)) := by rw [← Finset.sum_mul, unit, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mean_alice _) (nonnegative i)

theorem mean_mixture_upper {ι : Type*} [Fintype ι] (weights : ι → ℝ) (plans : ι → AlicePlan)
    (nonnegative : ∀ i, 0 ≤ weights i) (unit : ∑ i, weights i = 1) :
    (∑ i, weights i * meanPayoff (plans i) optimalBob) ≤ -(1/6:ℝ) := by
  calc
    (∑ i, weights i * meanPayoff (plans i) optimalBob) ≤ ∑ i, weights i * (-(1/6:ℝ)) :=
      Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (mean_bob _) (nonnegative i)
    _ = -(1/6:ℝ) := by rw [← Finset.sum_mul, unit, one_mul]

end BlindGame

open BlindGame in
theorem OMA.solution : type_of% @OMA.S_mo_514921.main := by
  refine ⟨fun _ _ => balanced_draw_score, optimalAlice, optimalBob, ?_,
    mean_alice, mean_bob, fun _ _ => mean_mixture_lower, fun _ _ => mean_mixture_upper⟩
  exact le_antisymm (mean_bob optimalAlice) (mean_alice optimalBob)
