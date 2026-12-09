import OMAStatements.S_mo_459313

/-!
# Packing bound for joint small-ball probabilities of coupled random walks on S¹

We prove both parts of `OMA.S_mo_459313.main`:
1. Shifting the first phase by `-a` (`shiftMap n (-a)`) preserves `phases (n + 1)` (by
   decomposing `Fin (n + 1) → Phase` via `MeasurableEquiv.piFinSuccAbove _ 0`, using
   translation invariance of `AddCircle.haarAddCircle` on the first coordinate).
   For any `a ≠ b` with `2 ε ≤ ‖direction a - direction b‖`, the preimages
   `(shiftMap n (-a))⁻¹' nearBoth σ ε` and `(shiftMap n (-b))⁻¹' nearBoth σ ε` are
   disjoint because the first-step coefficient `1 ^ (-σ)` equals `1`, giving
   `‖endpoint σ yₐ - endpoint σ y_b‖ = ‖direction a - direction b‖ ≥ 2 ε`.
   Summing their measures inside the probability space yields `|S| * P(nearBoth σ ε) ≤ 1`.
2. Specializing to `S = {0, 1/2}` (where `direction 0 = 1` and `direction (1/2) = -1` have
   distance `2 ≥ 2 ε` for `ε ≤ 1`) gives `P(nearBoth σ ε) ≤ 1 / 2`.
-/

namespace OMA.S_mo_459313_proof

open MeasureTheory OMA.S_mo_459313
open scoped ENNReal

private lemma direction_zero : direction (0 : Phase) = 1 := by
  simp [direction]

private lemma direction_norm_one (u : Phase) : ‖direction u‖ = 1 :=
  mem_sphere_zero_iff_norm.mp (AddCircle.toCircle u).2

private lemma direction_ne_zero (u : Phase) : direction u ≠ 0 := by
  intro h
  have hn := direction_norm_one u
  rw [h, norm_zero] at hn
  norm_num at hn

private lemma direction_add (u v : Phase) :
    direction (u + v) = direction u * direction v := by
  unfold direction
  rw [AddCircle.toCircle_add]
  rfl

private lemma direction_neg (u : Phase) :
    direction (-u) = (direction u)⁻¹ := by
  refine eq_inv_of_mul_eq_one_right ?_
  rw [← direction_add, add_neg_cancel, direction_zero]

private lemma norm_direction_neg_sub (a b : Phase) :
    ‖direction (-a) - direction (-b)‖ = ‖direction a - direction b‖ := by
  rw [direction_neg, direction_neg]
  have ha : direction a ≠ 0 := direction_ne_zero a
  have hb : direction b ≠ 0 := direction_ne_zero b
  have hid : (direction a)⁻¹ - (direction b)⁻¹ =
      -((direction a)⁻¹ * (direction b)⁻¹) * (direction a - direction b) := by
    field_simp [ha, hb]
    ring
  rw [hid, norm_mul, norm_neg, norm_mul, norm_inv, norm_inv,
    direction_norm_one, direction_norm_one]
  norm_num

private def shiftMap (n : ℕ) (a : Phase) (x : Fin (n + 1) → Phase) : Fin (n + 1) → Phase :=
  Fin.cases (x 0 + a) (fun i => x i.succ)

private lemma shiftMap_measurePreserving (n : ℕ) (a : Phase) :
    MeasurePreserving (shiftMap n a) (phases (n + 1)) (phases (n + 1)) := by
  let μ : Fin (n + 1) → Measure Phase := fun _ => AddCircle.haarAddCircle
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n + 1) => Phase) 0
  have he : MeasurePreserving e (phases (n + 1))
      ((μ 0).prod (Measure.pi fun j : Fin n => μ ((0 : Fin (n + 1)).succAbove j))) :=
    measurePreserving_piFinSuccAbove μ 0
  have hprod : MeasurePreserving (Prod.map (fun u : Phase => u + a) id)
      ((μ 0).prod (Measure.pi fun j : Fin n => μ ((0 : Fin (n + 1)).succAbove j)))
      ((μ 0).prod (Measure.pi fun j : Fin n => μ ((0 : Fin (n + 1)).succAbove j))) :=
    (measurePreserving_add_right AddCircle.haarAddCircle a).prod (MeasurePreserving.id _)
  have hcomp := (he.symm.comp hprod).comp he
  have hfun : ((⇑e.symm ∘ Prod.map (fun u : Phase => u + a) id) ∘ ⇑e) = shiftMap n a := by
    funext x
    ext i
    simp only [Function.comp_apply]
    change (e.symm ((e x).1 + a, (e x).2)) i = shiftMap n a x i
    have h0 := congrArg Prod.fst (e.apply_symm_apply ((e x).1 + a, (e x).2))
    have h2 := congrArg Prod.snd (e.apply_symm_apply ((e x).1 + a, (e x).2))
    refine Fin.cases ?_ (fun j => ?_) i
    · exact h0
    · exact congrFun h2 j
  rwa [hfun] at hcomp

private lemma continuous_endpoint (n : ℕ) (σ : ℝ) :
    Continuous (endpoint (n := n) σ) := by
  unfold endpoint direction
  refine continuous_finsetSum Finset.univ fun i _ => ?_
  exact (continuous_const : Continuous fun _ : Fin n → Phase =>
      (((i.val + 1 : ℕ) : ℝ) ^ (-σ) : ℝ)).smul
    (continuous_subtype_val.comp
      ((AddCircle.continuous_toCircle (T := (1 : ℝ))).comp
        (continuous_apply i : Continuous fun x : Fin n → Phase => x i)))

private lemma measurableSet_nearBoth (n : ℕ) (σ ε : ℝ) :
    MeasurableSet (nearBoth (n := n) σ ε) := by
  unfold nearBoth
  have h1 : IsOpen {x : Fin n → Phase | ‖endpoint σ x‖ < ε} :=
    isOpen_lt ((continuous_endpoint n σ).norm) continuous_const
  have h2 : IsOpen {x : Fin n → Phase | ‖endpoint (1 - σ) x‖ < ε} :=
    isOpen_lt ((continuous_endpoint n (1 - σ)).norm) continuous_const
  exact (h1.inter h2).measurableSet

private lemma endpoint_shift_sub (n : ℕ) (σ : ℝ) (a b : Phase) (x : Fin (n + 1) → Phase) :
    ‖endpoint σ (shiftMap n (-a) x) - endpoint σ (shiftMap n (-b) x)‖ =
      ‖direction a - direction b‖ := by
  unfold endpoint
  rw [Fin.sum_univ_succ, Fin.sum_univ_succ]
  simp only [shiftMap, Fin.cases_zero, Fin.cases_succ, Fin.val_zero, zero_add,
    Nat.cast_one, Real.one_rpow, one_smul]
  rw [add_sub_add_right_eq_sub, direction_add, direction_add, ← mul_sub,
    norm_mul, direction_norm_one, one_mul]
  exact norm_direction_neg_sub a b

private lemma part1 :
    ∀ (n : ℕ) (σ ε : ℝ) (S : Finset Phase),
      (↑S : Set Phase).Pairwise (fun a b => 2 * ε ≤ ‖direction a - direction b‖) →
      (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε) ≤ 1 := by
  intro n σ ε S hpair
  have _ : IsProbabilityMeasure (phases (n + 1)) := by
    unfold phases
    infer_instance
  let B : Phase → Set (Fin (n + 1) → Phase) :=
    fun a => (shiftMap n (-a)) ⁻¹' nearBoth σ ε
  have hmeas : ∀ a : Phase, MeasurableSet (B a) := fun a =>
    (measurableSet_nearBoth (n + 1) σ ε).preimage
      (shiftMap_measurePreserving n (-a)).measurable
  have hmeas_eq : ∀ a : Phase, phases (n + 1) (B a) = phases (n + 1) (nearBoth σ ε) :=
    fun a => (shiftMap_measurePreserving n (-a)).measure_preimage
      (measurableSet_nearBoth (n + 1) σ ε).nullMeasurableSet
  have hdisj : (↑S : Set Phase).PairwiseDisjoint B := by
    intro a ha b hb hab
    rw [Function.onFun, Set.disjoint_iff]
    intro x ⟨hxa, hxb⟩
    have ha_lt : ‖endpoint σ (shiftMap n (-a) x)‖ < ε := hxa.1
    have hb_lt : ‖endpoint σ (shiftMap n (-b) x)‖ < ε := hxb.1
    have hge : 2 * ε ≤ ‖direction a - direction b‖ := hpair ha hb hab
    have htri : ‖direction a - direction b‖ ≤
        ‖endpoint σ (shiftMap n (-a) x)‖ + ‖endpoint σ (shiftMap n (-b) x)‖ := by
      rw [← endpoint_shift_sub n σ a b x]
      exact norm_sub_le _ _
    linarith
  have hsum : ∑ a ∈ S, phases (n + 1) (B a) ≤ 1 := by
    rw [← measure_biUnion_finset hdisj (fun a _ => hmeas a)]
    calc
      phases (n + 1) (⋃ a ∈ S, B a) ≤ phases (n + 1) Set.univ := measure_mono (Set.subset_univ _)
      _ = 1 := measure_univ
  calc
    (S.card : ℝ≥0∞) * phases (n + 1) (nearBoth σ ε)
      = ∑ _ ∈ S, phases (n + 1) (nearBoth σ ε) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ = ∑ a ∈ S, phases (n + 1) (B a) := Finset.sum_congr rfl fun a _ => (hmeas_eq a).symm
    _ ≤ 1 := hsum

private lemma part2 :
    ∀ (n : ℕ) (σ ε : ℝ), ε ≤ 1 →
      phases (n + 1) (nearBoth σ ε) ≤ 1 / 2 := by
  intro n σ ε hε
  let a0 : Phase := 0
  let a1 : Phase := ((1 / 2 : ℝ) : Phase)
  have hd0 : direction a0 = 1 := direction_zero
  have ha1_ne0 : a1 ≠ 0 := by
    intro h
    have hmem : -(1 / 2 : ℝ) + 0 ∈ AddSubgroup.zmultiples (1 : ℝ) :=
      QuotientAddGroup.eq.mp h
    rcases hmem with ⟨k, hk⟩
    simp only [zsmul_eq_mul, mul_one, add_zero] at hk
    have hk2 : ((2 * k : ℤ) : ℝ) = (-1 : ℤ) := by
      push_cast
      linarith
    have hk2_int : (2 * k : ℤ) = -1 := by exact_mod_cast hk2
    omega
  have ha1_add : a1 + a1 = 0 := by
    have h : a1 + a1 = ((1 / 2 + 1 / 2 : ℝ) : Phase) := by
      simp [a1, QuotientAddGroup.mk_add]
    rw [h, show (1 / 2 + 1 / 2 : ℝ) = 1 by norm_num]
    exact AddCircle.coe_period 1
  have hd1 : direction a1 = -1 := by
    have hsq : direction a1 ^ 2 = 1 := by
      rw [sq, ← direction_add, ha1_add, direction_zero]
    rcases sq_eq_one_iff.mp hsq with h1 | h1
    · exfalso
      have hcircle : AddCircle.toCircle a1 = AddCircle.toCircle (0 : Phase) := by
        ext
        exact h1.trans direction_zero.symm
      exact ha1_ne0 (AddCircle.injective_toCircle (by norm_num) hcircle)
    · exact h1
  let S : Finset Phase := {a0, a1}
  have hcard : S.card = 2 := Finset.card_pair ha1_ne0.symm
  have hpair : (↑S : Set Phase).Pairwise (fun a b => 2 * ε ≤ ‖direction a - direction b‖) := by
    intro x hx y hy hxy
    simp only [S, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact (hxy rfl).elim
    · rw [hd0, hd1]
      have : ‖(1 : ℂ) - (-1 : ℂ)‖ = 2 := by
        rw [show (1 : ℂ) - (-1 : ℂ) = (2 : ℝ) by norm_num, Complex.norm_real]
        norm_num
      linarith
    · rw [hd0, hd1]
      have : ‖(-1 : ℂ) - (1 : ℂ)‖ = 2 := by
        rw [show (-1 : ℂ) - (1 : ℂ) = (-2 : ℝ) by norm_num, Complex.norm_real]
        norm_num
      linarith
    · exact (hxy rfl).elim
  have hbound := part1 n σ ε S hpair
  rw [hcard, Nat.cast_two] at hbound
  exact ENNReal.le_div_iff_mul_le (Or.inl (by norm_num)) (Or.inl (by norm_num)) |>.mpr
    (by simpa [mul_comm] using hbound)

end OMA.S_mo_459313_proof

open OMA.S_mo_459313_proof in
theorem OMA.solution : type_of% @OMA.S_mo_459313.main :=
  ⟨part1, part2⟩
