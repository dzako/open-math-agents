import OMAStatements.S_mo_96538
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Dynamics.Ergodic.Ergodic

/-!
# Disproof for MathOverflow 96538

We refute the Bowen-ball resampling convergence conjecture using the two-sided uniform
Bernoulli shift on `ℤ → Fin 3`
equipped with a path-based metric at coordinate `0` (`dist x y < 7 / 4 ↔ |x 0 - y 0| ≤ 1`).
Because the Bowen ball condition at radius `δ = 7 / 4` factors independently across
coordinates `0, ..., n - 1` and fails transitivity on `{0, 1, 2}`, for `A = {x | x 0 = 1}`
(`μ A = 1 / 3`) the resampling ratio satisfies `∫ f_n dμ = 4 / 9` for every `n ≥ 1`.
-/

open MeasureTheory Filter
open scoped ENNReal

namespace OMA.S_mo_96538_Proof

private structure ShiftX where
  toFun : ℤ → Fin 3

private lemma shiftX_ext {x y : ShiftX} (h : ∀ k : ℤ, x.toFun k = y.toFun k) : x = y := by
  cases x
  cases y
  congr 1
  exact funext h

private def diffInd (a b : Fin 3) : ℝ := if a = b then 0 else 1

private lemma diffInd_self (a : Fin 3) : diffInd a a = 0 := by simp [diffInd]

private lemma diffInd_comm (a b : Fin 3) : diffInd a b = diffInd b a := by
  by_cases h : a = b
  · subst h; rfl
  · simp [diffInd, h, Ne.symm h]

private lemma diffInd_nonneg (a b : Fin 3) : 0 ≤ diffInd a b := by
  unfold diffInd; split_ifs <;> norm_num

private lemma diffInd_le_one (a b : Fin 3) : diffInd a b ≤ 1 := by
  unfold diffInd; split_ifs <;> norm_num

private lemma diffInd_triangle (a b c : Fin 3) : diffInd a c ≤ diffInd a b + diffInd b c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> simp [diffInd]

private noncomputable def tailTerm (x y : ShiftX) (k : ℕ) : ℝ :=
  (1 / 4 : ℝ) ^ (k + 1) *
    (diffInd (x.toFun (k + 1 : ℤ)) (y.toFun (k + 1 : ℤ)) +
     diffInd (x.toFun (-(k + 1 : ℤ))) (y.toFun (-(k + 1 : ℤ))))

private lemma tailTerm_nonneg (x y : ShiftX) (k : ℕ) : 0 ≤ tailTerm x y k :=
  mul_nonneg (by positivity) (add_nonneg (diffInd_nonneg _ _) (diffInd_nonneg _ _))

private lemma tailTerm_le (x y : ShiftX) (k : ℕ) :
    tailTerm x y k ≤ (1 / 4 : ℝ) ^ (k + 1) * 2 := by
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  linarith [diffInd_le_one (x.toFun (k + 1 : ℤ)) (y.toFun (k + 1 : ℤ)),
    diffInd_le_one (x.toFun (-(k + 1 : ℤ))) (y.toFun (-(k + 1 : ℤ)))]

private lemma summable_tailBound : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ (k + 1) * 2) := by
  have h : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ k) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  simpa [pow_succ'] using (h.mul_left (1 / 4 : ℝ)).mul_right 2

private lemma tailBound_tsum : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) * 2) = 2 / 3 := by
  have hgeom : (∑' k : ℕ, (1 / 4 : ℝ) ^ k) = 4 / 3 := by
    rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]
    norm_num
  have hmul : (∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) * 2) =
      ((1 / 4 : ℝ) * ∑' k : ℕ, (1 / 4 : ℝ) ^ k) * 2 := by
    simp_rw [pow_succ']
    rw [tsum_mul_right, tsum_mul_left]
  rw [hmul, hgeom]
  norm_num

private lemma summable_tailTerm (x y : ShiftX) : Summable (tailTerm x y) :=
  Summable.of_nonneg_of_le (tailTerm_nonneg x y) (tailTerm_le x y) summable_tailBound

private noncomputable def tailDist (x y : ShiftX) : ℝ := ∑' k : ℕ, tailTerm x y k

private noncomputable def shiftDist (x y : ShiftX) : ℝ :=
  |((x.toFun 0 : ℕ) : ℝ) - ((y.toFun 0 : ℕ) : ℝ)| + tailDist x y

private lemma tailDist_nonneg (x y : ShiftX) : 0 ≤ tailDist x y :=
  tsum_nonneg (tailTerm_nonneg x y)

private lemma tailDist_le (x y : ShiftX) : tailDist x y ≤ 2 / 3 := by
  rw [← tailBound_tsum]
  exact (summable_tailTerm x y).tsum_le_tsum (tailTerm_le x y) summable_tailBound

private lemma coord_eq_of_tailDist_zero {x y : ShiftX} (ht0 : tailDist x y = 0)
    (k : ℤ) (hk : k ≠ 0) : x.toFun k = y.toFun k := by
  let m : ℕ := k.natAbs - 1
  have hle : tailTerm x y m ≤ tailDist x y :=
    (summable_tailTerm x y).le_tsum m fun j _ => tailTerm_nonneg x y j
  have hm0 : tailTerm x y m = 0 := le_antisymm (ht0 ▸ hle) (tailTerm_nonneg x y m)
  have hpos : (0 : ℝ) < (1 / 4 : ℝ) ^ (m + 1) := by positivity
  have hsum0 : diffInd (x.toFun (m + 1 : ℤ)) (y.toFun (m + 1 : ℤ)) +
      diffInd (x.toFun (-(m + 1 : ℤ))) (y.toFun (-(m + 1 : ℤ))) = 0 :=
    (mul_eq_zero.mp hm0).resolve_left hpos.ne'
  have h1 : diffInd (x.toFun (m + 1 : ℤ)) (y.toFun (m + 1 : ℤ)) = 0 := by
    linarith [diffInd_nonneg (x.toFun (m + 1 : ℤ)) (y.toFun (m + 1 : ℤ)),
      diffInd_nonneg (x.toFun (-(m + 1 : ℤ))) (y.toFun (-(m + 1 : ℤ)))]
  have h2 : diffInd (x.toFun (-(m + 1 : ℤ))) (y.toFun (-(m + 1 : ℤ))) = 0 := by
    linarith [diffInd_nonneg (x.toFun (m + 1 : ℤ)) (y.toFun (m + 1 : ℤ)),
      diffInd_nonneg (x.toFun (-(m + 1 : ℤ))) (y.toFun (-(m + 1 : ℤ)))]
  rcases Int.lt_trichotomy k 0 with hk_neg | hk0 | hk_pos
  · have hm_eq : k = -(m + 1 : ℤ) := by dsimp [m]; omega
    rw [hm_eq]
    by_contra hne
    rw [diffInd, if_neg hne] at h2
    norm_num at h2
  · exact absurd hk0 hk
  · have hm_eq : k = (m + 1 : ℤ) := by dsimp [m]; omega
    rw [hm_eq]
    by_contra hne
    rw [diffInd, if_neg hne] at h1
    norm_num at h1

private noncomputable instance : MetricSpace ShiftX where
  dist := shiftDist
  dist_self x := by
    have h0 : ∀ k, tailTerm x x k = 0 := fun k => by simp [tailTerm, diffInd_self]
    simp [shiftDist, tailDist, h0]
  dist_comm x y := by
    have hterm : ∀ k, tailTerm x y k = tailTerm y x k := fun k => by simp [tailTerm, diffInd_comm]
    simp only [shiftDist, tailDist, abs_sub_comm]
    congr 1
    exact tsum_congr hterm
  dist_triangle x y z := by
    have h0 : |((x.toFun 0 : ℕ) : ℝ) - ((z.toFun 0 : ℕ) : ℝ)| ≤
        |((x.toFun 0 : ℕ) : ℝ) - ((y.toFun 0 : ℕ) : ℝ)| +
        |((y.toFun 0 : ℕ) : ℝ) - ((z.toFun 0 : ℕ) : ℝ)| := abs_sub_le _ _ _
    have htail : tailDist x z ≤ tailDist x y + tailDist y z := by
      unfold tailDist
      rw [← (summable_tailTerm x y).tsum_add (summable_tailTerm y z)]
      refine (summable_tailTerm x z).tsum_le_tsum (fun k => ?_)
        ((summable_tailTerm x y).add (summable_tailTerm y z))
      simp only [tailTerm, ← mul_add]
      refine mul_le_mul_of_nonneg_left ?_ (by positivity)
      linarith [diffInd_triangle (x.toFun (k + 1 : ℤ)) (y.toFun (k + 1 : ℤ)) (z.toFun (k + 1 : ℤ)),
        diffInd_triangle (x.toFun (-(k + 1 : ℤ))) (y.toFun (-(k + 1 : ℤ))) (z.toFun (-(k + 1 : ℤ)))]
    simp only [shiftDist]
    linarith
  eq_of_dist_eq_zero {x y} h := by
    have h0 : |((x.toFun 0 : ℕ) : ℝ) - ((y.toFun 0 : ℕ) : ℝ)| = 0 := by
      have : |((x.toFun 0 : ℕ) : ℝ) - ((y.toFun 0 : ℕ) : ℝ)| + tailDist x y = 0 := h
      linarith [tailDist_nonneg x y, abs_nonneg (((x.toFun 0 : ℕ) : ℝ) - ((y.toFun 0 : ℕ) : ℝ))]
    have hx0 : x.toFun 0 = y.toFun 0 :=
      Fin.ext (Nat.cast_injective (R := ℝ) (sub_eq_zero.mp (abs_eq_zero.mp h0)))
    have ht0 : tailDist x y = 0 := by
      have : |((x.toFun 0 : ℕ) : ℝ) - ((y.toFun 0 : ℕ) : ℝ)| + tailDist x y = 0 := h
      linarith
    refine shiftX_ext fun k => ?_
    by_cases hk : k = 0
    · exact hk ▸ hx0
    · exact coord_eq_of_tailDist_zero ht0 k hk

private def shiftToPi : (ℤ → Fin 3) ≃ ShiftX where
  toFun := ShiftX.mk
  invFun := ShiftX.toFun
  left_inv _ := rfl
  right_inv _ := rfl

private lemma continuous_shiftToPi : Continuous (shiftToPi : (ℤ → Fin 3) → ShiftX) := by
  rw [Metric.continuous_iff']
  intro f ε hε
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one hε (by norm_num : (1 / 4 : ℝ) < 1)
  let U : Set (ℤ → Fin 3) :=
    {g | g 0 = f 0 ∧ ∀ k : Fin K,
      g ((k : ℕ) + 1 : ℤ) = f ((k : ℕ) + 1 : ℤ) ∧
      g (-((k : ℕ) + 1 : ℤ)) = f (-((k : ℕ) + 1 : ℤ))}
  have hU_open : IsOpen U := by
    have h0 : IsOpen {g : ℤ → Fin 3 | g 0 = f 0} :=
      show IsOpen ((fun g : ℤ → Fin 3 => g 0) ⁻¹' {f 0}) from
        (isOpen_discrete {f 0}).preimage (continuous_apply 0)
    have hrest : IsOpen {g : ℤ → Fin 3 | ∀ k : Fin K,
        g ((k : ℕ) + 1 : ℤ) = f ((k : ℕ) + 1 : ℤ) ∧
        g (-((k : ℕ) + 1 : ℤ)) = f (-((k : ℕ) + 1 : ℤ))} := by
      have heq : {g : ℤ → Fin 3 | ∀ k : Fin K,
          g ((k : ℕ) + 1 : ℤ) = f ((k : ℕ) + 1 : ℤ) ∧
          g (-((k : ℕ) + 1 : ℤ)) = f (-((k : ℕ) + 1 : ℤ))} =
          ⋂ k : Fin K,
            (((fun g : ℤ → Fin 3 => g ((k : ℕ) + 1 : ℤ)) ⁻¹' {f ((k : ℕ) + 1 : ℤ)}) ∩
             ((fun g : ℤ → Fin 3 => g (-((k : ℕ) + 1 : ℤ))) ⁻¹' {f (-((k : ℕ) + 1 : ℤ))})) := by
        ext g; simp
      rw [heq]
      refine isOpen_iInter_of_finite fun k => ?_
      exact ((isOpen_discrete {f ((k : ℕ) + 1 : ℤ)}).preimage
          (continuous_apply ((k : ℕ) + 1 : ℤ))).inter
        ((isOpen_discrete {f (-((k : ℕ) + 1 : ℤ))}).preimage
          (continuous_apply (-((k : ℕ) + 1 : ℤ))))
    exact h0.inter hrest
  refine Filter.mem_of_superset (hU_open.mem_nhds ⟨rfl, fun _ => ⟨rfl, rfl⟩⟩) fun g hg => ?_
  change shiftDist ⟨g⟩ ⟨f⟩ < ε
  have h0 : |((g 0 : ℕ) : ℝ) - ((f 0 : ℕ) : ℝ)| = 0 := by simp [hg.1]
  have hterm_zero : ∀ k < K, tailTerm ⟨g⟩ ⟨f⟩ k = 0 := fun k hk => by
    have hpair := hg.2 ⟨k, hk⟩
    dsimp only [tailTerm]
    rw [hpair.1, hpair.2]
    simp [diffInd_self]
  have hsplit := (summable_tailTerm ⟨g⟩ ⟨f⟩).sum_add_tsum_nat_add K
  have hsum0 : (∑ k ∈ Finset.range K, tailTerm ⟨g⟩ ⟨f⟩ k) = 0 :=
    Finset.sum_eq_zero fun k hk => hterm_zero k (Finset.mem_range.mp hk)
  have htail_eq : tailDist ⟨g⟩ ⟨f⟩ = ∑' k : ℕ, tailTerm ⟨g⟩ ⟨f⟩ (k + K) := by
    unfold tailDist
    rw [← hsplit, hsum0, zero_add]
  have hsum_tail : Summable (fun k : ℕ => tailTerm ⟨g⟩ ⟨f⟩ (k + K)) :=
    (summable_tailTerm ⟨g⟩ ⟨f⟩).comp_injective (add_left_injective K)
  have hbound_seq : Summable (fun k : ℕ => (1 / 4 : ℝ) ^ K * ((1 / 4 : ℝ) ^ (k + 1) * 2)) :=
    summable_tailBound.mul_left ((1 / 4 : ℝ) ^ K)
  have hle_sum : (∑' k : ℕ, tailTerm ⟨g⟩ ⟨f⟩ (k + K)) ≤
      ∑' k : ℕ, (1 / 4 : ℝ) ^ K * ((1 / 4 : ℝ) ^ (k + 1) * 2) := by
    refine hsum_tail.tsum_le_tsum (fun k => ?_) hbound_seq
    have hpow : (1 / 4 : ℝ) ^ (k + K + 1) = (1 / 4 : ℝ) ^ K * (1 / 4 : ℝ) ^ (k + 1) := by
      rw [← pow_add]; congr 1; omega
    calc
      tailTerm ⟨g⟩ ⟨f⟩ (k + K)
          ≤ (1 / 4 : ℝ) ^ (k + K + 1) * 2 := tailTerm_le ⟨g⟩ ⟨f⟩ (k + K)
      _ = (1 / 4 : ℝ) ^ K * ((1 / 4 : ℝ) ^ (k + 1) * 2) := by rw [hpow, mul_assoc]
  have hfinal : shiftDist ⟨g⟩ ⟨f⟩ ≤ (1 / 4 : ℝ) ^ K * (2 / 3) := by
    rw [shiftDist, h0, zero_add, htail_eq]
    calc
      (∑' k : ℕ, tailTerm ⟨g⟩ ⟨f⟩ (k + K))
          ≤ ∑' k : ℕ, (1 / 4 : ℝ) ^ K * ((1 / 4 : ℝ) ^ (k + 1) * 2) := hle_sum
      _ = (1 / 4 : ℝ) ^ K * ∑' k : ℕ, (1 / 4 : ℝ) ^ (k + 1) * 2 := tsum_mul_left
      _ = (1 / 4 : ℝ) ^ K * (2 / 3) := by rw [tailBound_tsum]
  linarith

private noncomputable def homeoPi : (ℤ → Fin 3) ≃ₜ ShiftX :=
  continuous_shiftToPi.homeoOfEquivCompactToT2

private lemma homeoPi_apply (f : ℤ → Fin 3) : (homeoPi f).toFun = f := rfl

private instance : CompactSpace ShiftX := homeoPi.compactSpace

private noncomputable instance : MeasurableSpace ShiftX := borel ShiftX

private instance : BorelSpace ShiftX := ⟨rfl⟩

private def shiftPiEquiv : (ℤ → Fin 3) ≃ (ℤ → Fin 3) where
  toFun f k := f (k + 1)
  invFun f k := f (k - 1)
  left_inv f := funext fun k => by simp
  right_inv f := funext fun k => by simp

private def shiftPiHomeo : (ℤ → Fin 3) ≃ₜ (ℤ → Fin 3) where
  toEquiv := shiftPiEquiv
  continuous_toFun := continuous_pi fun k => continuous_apply (k + 1)
  continuous_invFun := continuous_pi fun k => continuous_apply (k - 1)

private noncomputable def T : ShiftX ≃ₜ ShiftX :=
  (homeoPi.symm.trans shiftPiHomeo).trans homeoPi

private lemma T_apply (x : ShiftX) (k : ℤ) : (T x).toFun k = x.toFun (k + 1) := rfl

private lemma T_iterate_apply (n : ℕ) (x : ShiftX) (k : ℤ) :
    (T^[n] x).toFun k = x.toFun (k + n) := by
  induction n generalizing k with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', T_apply, ih]
    congr 1; push_cast; ring

private lemma T_iterate_apply_zero (n : ℕ) (x : ShiftX) :
    (T^[n] x).toFun 0 = x.toFun n := by
  simpa using T_iterate_apply n x 0

private lemma dist_lt_seven_fourths_iff (x y : ShiftX) :
    dist x y < 7 / 4 ↔ |((x.toFun 0 : ℤ) - (y.toFun 0 : ℤ))| ≤ 1 := by
  change shiftDist x y < 7 / 4 ↔ _
  have hcast : ((|((x.toFun 0 : ℤ) - (y.toFun 0 : ℤ))| : ℤ) : ℝ) =
      |((x.toFun 0 : ℕ) : ℝ) - ((y.toFun 0 : ℕ) : ℝ)| := by
    rw [Int.cast_abs]; push_cast; rfl
  constructor
  · intro h
    by_contra hnot
    have ha : 2 ≤ |((x.toFun 0 : ℤ) - (y.toFun 0 : ℤ))| := by
      have hx3 := (x.toFun 0).2
      have hy3 := (y.toFun 0).2
      omega
    have hr : (2 : ℝ) ≤ |((x.toFun 0 : ℕ) : ℝ) - ((y.toFun 0 : ℕ) : ℝ)| := by
      rw [← hcast]; exact_mod_cast ha
    unfold shiftDist at h
    linarith [tailDist_nonneg x y]
  · intro hle
    have hr : |((x.toFun 0 : ℕ) : ℝ) - ((y.toFun 0 : ℕ) : ℝ)| ≤ 1 := by
      rw [← hcast]; exact_mod_cast hle
    unfold shiftDist
    linarith [tailDist_le x y]

private lemma count_finset_fin3 (s : Finset (Fin 3)) :
    Measure.count (s : Set (Fin 3)) = (s.card : ℝ≥0∞) := by
  have heq : (s : Set (Fin 3)) = ⋃ a ∈ s, ({a} : Set (Fin 3)) := by ext a; simp
  rw [heq, measure_biUnion_finset (fun a _ b _ hab => by simp [hab])
    (fun _ _ => MeasurableSet.of_discrete)]
  simp

private noncomputable def ν₀ : Measure (Fin 3) := (1 / 3 : ℝ≥0∞) • Measure.count

private lemma isProb_ν₀ : IsProbabilityMeasure ν₀ := by
  rw [isProbabilityMeasure_iff, ν₀, Measure.smul_apply, smul_eq_mul]
  have huniv : (Set.univ : Set (Fin 3)) = ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by simp
  rw [huniv, count_finset_fin3, Finset.card_fin]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private noncomputable def μ₀ : Measure (ℤ → Fin 3) :=
  @Measure.infinitePi ℤ (fun _ => Fin 3) (fun _ => inferInstance) (fun _ => ν₀)

private lemma isProb_μ₀ : IsProbabilityMeasure μ₀ := by
  have := isProb_ν₀
  rw [isProbabilityMeasure_iff]
  have h0 : (Set.univ : Set (ℤ → Fin 3)) = Set.pi ((∅ : Finset ℤ) : Set ℤ) (fun _ => Set.univ) := by
    simp
  rw [h0, μ₀, Measure.infinitePi_pi (fun _ => ν₀) (fun _ h => absurd h (Finset.notMem_empty _))]
  simp

private lemma measurePreserving_shiftPi : MeasurePreserving shiftPiEquiv μ₀ μ₀ := by
  have := isProb_ν₀
  have := isProb_μ₀
  have hm : Measurable (shiftPiEquiv : (ℤ → Fin 3) → (ℤ → Fin 3)) :=
    measurable_pi_lambda _ fun k => measurable_pi_apply (k + 1)
  refine ⟨hm, ?_⟩
  refine Measure.eq_infinitePi (fun _ : ℤ => ν₀) fun s t ht => ?_
  rw [Measure.map_apply hm (MeasurableSet.pi (Finset.countable_toSet s) fun i _ => ht i)]
  have hpre : shiftPiEquiv ⁻¹' Set.pi (s : Set ℤ) t =
      Set.pi ((s.image (· + 1) : Finset ℤ) : Set ℤ) (fun j => t (j - 1)) := by
    ext f
    simp only [Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image]
    exact ⟨fun h j ⟨i, hi, hij⟩ => by subst hij; simpa [shiftPiEquiv] using h i hi,
           fun h i hi => by simpa [shiftPiEquiv] using h (i + 1) ⟨i, hi, rfl⟩⟩
  rw [hpre, μ₀, Measure.infinitePi_pi (fun _ => ν₀) fun j _ => ht (j - 1),
    Finset.prod_image (fun a _ b _ h => by omega)]
  refine Finset.prod_congr rfl fun i _ => ?_
  simp

private def IsCylinder (A : Set (ℤ → Fin 3)) : Prop :=
  ∃ (I : Finset ℤ) (S : Finset (I → Fin 3)),
    A = {f | ∃ u ∈ S, ∀ i : I, f i.1 = u i}

private lemma isCylinder_measurable {A : Set (ℤ → Fin 3)} (hA : IsCylinder A) :
    MeasurableSet A := by
  rcases hA with ⟨I, S, rfl⟩
  have heq : {f : ℤ → Fin 3 | ∃ u ∈ S, ∀ i : I, f i.1 = u i} =
      ⋃ u ∈ S, {f | ∀ i : I, f i.1 = u i} := by ext f; simp
  rw [heq]
  refine Finset.measurableSet_biUnion S fun u _ => ?_
  have heq2 : {f : ℤ → Fin 3 | ∀ i : I, f i.1 = u i} =
      ⋂ i : I, (fun f : ℤ → Fin 3 => f i.1) ⁻¹' {u i} := by ext f; simp
  rw [heq2]
  exact MeasurableSet.iInter fun i =>
    (measurable_pi_apply i.1) (measurableSet_singleton (u i))

private lemma cylinder_approx (E : Set (ℤ → Fin 3)) (hE : MeasurableSet E) :
    ∀ ε : ℝ≥0∞, 0 < ε → ∃ A : Set (ℤ → Fin 3),
      IsCylinder A ∧ MeasurableSet A ∧ μ₀ (symmDiff E A) < ε := by
  have := isProb_μ₀
  let gen : Set (Set (ℤ → Fin 3)) :=
    {t | ∃ (I : Finset ℤ) (f : ℤ → Set (Fin 3)), t = Set.pi (I : Set ℤ) f}
  have hpi : IsPiSystem gen := by
    rintro _ ⟨I₁, f₁, rfl⟩ _ ⟨I₂, f₂, rfl⟩ _
    refine ⟨I₁ ∪ I₂, fun i => (if i ∈ I₁ then f₁ i else Set.univ) ∩
        (if i ∈ I₂ then f₂ i else Set.univ), ?_⟩
    ext g
    simp only [Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_union]
    constructor
    · rintro ⟨h1, h2⟩ i _
      refine ⟨?_, ?_⟩
      · by_cases hi : i ∈ I₁ <;> simp [hi, h1]
      · by_cases hi : i ∈ I₂ <;> simp [hi, h2]
    · intro h
      exact ⟨fun i hi => by have := (h i (Or.inl hi)).1; simp [hi] at this; exact this,
             fun i hi => by have := (h i (Or.inr hi)).2; simp [hi] at this; exact this⟩
  have heq_m : (MeasurableSpace.pi : MeasurableSpace (ℤ → Fin 3)) =
      MeasurableSpace.generateFrom gen := by
    apply le_antisymm
    · refine iSup_le fun i s ⟨t, _, hts⟩ => ?_
      subst hts
      refine MeasurableSpace.measurableSet_generateFrom ⟨{i}, fun _ => t, ?_⟩
      ext f; simp
    · refine MeasurableSpace.generateFrom_le ?_
      rintro _ ⟨I, f, rfl⟩
      exact MeasurableSet.pi (Finset.countable_toSet I) fun _ _ => MeasurableSet.of_discrete
  refine MeasurableSpace.induction_on_inter heq_m hpi (m := MeasurableSpace.pi)
    (C := fun t _ => ∀ ε : ℝ≥0∞, 0 < ε → ∃ A, IsCylinder A ∧ MeasurableSet A ∧ μ₀ (symmDiff t A) < ε)
    ?_ ?_ ?_ ?_ E hE
  · intro ε hε
    exact ⟨∅, ⟨∅, ∅, by ext f; simp⟩, MeasurableSet.empty, by simpa⟩
  · rintro _ ⟨I, f, rfl⟩ ε hε
    classical
    let S : Finset (I → Fin 3) := Finset.univ.filter fun u : I → Fin 3 => ∀ i : I, u i ∈ f i.1
    let A : Set (ℤ → Fin 3) := {g | ∃ u ∈ S, ∀ i : I, g i.1 = u i}
    have hAt : A = Set.pi (I : Set ℤ) f := by
      ext g
      simp only [A, S, Set.mem_ofPred_eq, Finset.mem_filter, Finset.mem_univ, true_and,
        Set.mem_pi, Finset.mem_coe]
      constructor
      · rintro ⟨u, hu, hgu⟩ i hi; rw [hgu ⟨i, hi⟩]; exact hu ⟨i, hi⟩
      · intro hg; exact ⟨fun i => g i.1, fun i => hg i.1 i.2, fun _ => rfl⟩
    refine ⟨A, ⟨I, S, rfl⟩, isCylinder_measurable ⟨I, S, rfl⟩, ?_⟩
    rw [hAt, symmDiff_self]
    simpa using hε
  · intro t _ iht ε hε
    obtain ⟨A, ⟨I, S, rfl⟩, _, hlt⟩ := iht ε hε
    let Ac : Set (ℤ → Fin 3) := {f | ∃ u ∈ Finset.univ \ S, ∀ i : I, f i.1 = u i}
    have hAc_eq : Ac = ({f : ℤ → Fin 3 | ∃ u ∈ S, ∀ i : I, f i.1 = u i})ᶜ := by
      ext f
      simp only [Ac, Set.mem_compl_iff, Set.mem_ofPred_eq, Finset.mem_sdiff, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨u, hu, hfu⟩ ⟨v, hv, hfv⟩
        have huv : u = v := funext fun i => (hfu i).symm.trans (hfv i)
        exact hu (huv ▸ hv)
      · intro hnot
        exact ⟨fun i => f i.1, fun hin => hnot ⟨fun i => f i.1, hin, fun _ => rfl⟩, fun _ => rfl⟩
    have hsym_c : ∀ X Y : Set (ℤ → Fin 3), symmDiff Xᶜ Yᶜ = symmDiff X Y := by
      intro X Y
      ext x
      change (x ∈ Xᶜ \ Yᶜ ∨ x ∈ Yᶜ \ Xᶜ) ↔ (x ∈ X \ Y ∨ x ∈ Y \ X)
      simp only [Set.mem_sdiff, Set.mem_compl_iff]
      tauto
    refine ⟨Ac, ⟨I, Finset.univ \ S, rfl⟩, isCylinder_measurable ⟨I, Finset.univ \ S, rfl⟩, ?_⟩
    rw [hAc_eq, hsym_c]
    exact hlt
  · intro fn _ hfm ih ε hε
    by_cases hεtop : ε = ⊤
    · refine ⟨∅, ⟨∅, ∅, by ext f; simp⟩, MeasurableSet.empty, ?_⟩
      rw [hεtop]
      exact lt_of_le_of_lt (measure_mono (Set.subset_univ _)) (by simp)
    let L : ℝ≥0∞ := μ₀ (⋃ n, fn n)
    have hε2 : (0 : ℝ≥0∞) < ε / 2 := ENNReal.half_pos hε.ne'
    have hε2_ne_top : ε / 2 ≠ ⊤ := ENNReal.div_ne_top hεtop (by norm_num)
    by_cases hL : L ≤ ε / 2
    · refine ⟨∅, ⟨∅, ∅, by ext f; simp⟩, MeasurableSet.empty, ?_⟩
      have hsd : symmDiff (⋃ n, fn n) ∅ = ⋃ n, fn n := by simp [symmDiff]
      rw [hsd]
      exact lt_of_le_of_lt hL (ENNReal.half_lt_self hε.ne' hεtop)
    · have hLgt : ε / 2 < L := lt_of_not_ge hL
      let U : ℕ → Set (ℤ → Fin 3) := fun N => ⋃ n ∈ Finset.range N, fn n
      have hU_eq : (⋃ N : ℕ, U N) = ⋃ n : ℕ, fn n := by
        ext f
        simp only [U, Set.mem_iUnion, Finset.mem_range]
        exact ⟨fun ⟨N, n, _, h⟩ => ⟨n, h⟩, fun ⟨n, h⟩ => ⟨n + 1, n, Nat.lt_succ_self n, h⟩⟩
      have hU_mono : Monotone U := fun m n hmn =>
        Set.biUnion_subset_biUnion_left fun k hk =>
          Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hk) hmn)
      have htend : Tendsto (fun N : ℕ => μ₀ (U N)) atTop (nhds L) := by
        change Tendsto (⇑μ₀ ∘ U) atTop (nhds L)
        simpa [L, hU_eq] using tendsto_measure_iUnion_atTop hU_mono
      have hL_ne0 : L ≠ 0 := ne_of_gt (lt_of_le_of_lt (by positivity : (0 : ℝ≥0∞) ≤ ε / 2) hLgt)
      have hL_sub : L - ε / 2 < L := ENNReal.sub_lt_self (measure_ne_top μ₀ _) hL_ne0 hε2.ne'
      obtain ⟨N, hN⟩ := (htend.eventually (lt_mem_nhds hL_sub)).exists
      have hsub_pos : 0 < L - ε / 2 := tsub_pos_of_lt hLgt
      have hUN_pos : 0 < μ₀ (U N) := lt_trans hsub_pos hN
      have hNpos : 0 < N := by
        by_contra hN0
        have hNz : N = 0 := Nat.le_zero.mp (not_lt.mp hN0)
        simp [U, hNz] at hUN_pos
      have hUN_meas : MeasurableSet (U N) := Finset.measurableSet_biUnion _ fun n _ => hfm n
      have hUN_sub : U N ⊆ ⋃ n, fn n := Set.iUnion₂_subset fun n _ => Set.subset_iUnion fn n
      have hadd : μ₀ (U N) + μ₀ ((⋃ n, fn n) \ U N) = L := by
        rw [← measure_union disjoint_sdiff_self_right ((MeasurableSet.iUnion hfm).diff hUN_meas),
          Set.union_sdiff_cancel hUN_sub]
      have hdiff_tail : μ₀ ((⋃ n, fn n) \ U N) < ε / 2 := by
        by_contra hnot
        have hge : ε / 2 ≤ μ₀ ((⋃ n, fn n) \ U N) := le_of_not_gt hnot
        have h1 : μ₀ (U N) + ε / 2 ≤ L := by
          rw [← hadd]; exact add_le_add le_rfl hge
        have h2 : L < μ₀ (U N) + ε / 2 := by
          calc L = (L - ε / 2) + ε / 2 := (tsub_add_cancel_of_le (le_of_lt hLgt)).symm
            _ < μ₀ (U N) + ε / 2 := ENNReal.add_lt_add_right hε2_ne_top hN
        exact absurd (lt_of_lt_of_le h2 h1) (lt_irrefl L)
      let δ : ℝ≥0∞ := (ε / 2) / N
      have hδ : 0 < δ := ENNReal.div_pos hε2.ne' (ENNReal.natCast_ne_top N)
      have hδ_ne_top : δ ≠ ⊤ :=
        ENNReal.div_ne_top hε2_ne_top (Nat.cast_ne_zero.mpr hNpos.ne')
      have hN_mul_δ : (N : ℝ≥0∞) * δ = ε / 2 :=
        ENNReal.mul_div_cancel (Nat.cast_ne_zero.mpr hNpos.ne') (ENNReal.natCast_ne_top N)
      classical
      let An : ℕ → Set (ℤ → Fin 3) := fun n => Classical.choose (ih n δ hδ)
      have hAn_cyl : ∀ n, IsCylinder (An n) := fun n => (Classical.choose_spec (ih n δ hδ)).1
      have hAn_lt : ∀ n, μ₀ (symmDiff (fn n) (An n)) < δ :=
        fun n => (Classical.choose_spec (ih n δ hδ)).2.2
      let In : ℕ → Finset ℤ := fun n => Classical.choose (hAn_cyl n)
      let Sn : (n : ℕ) → Finset (In n → Fin 3) :=
        fun n => Classical.choose (Classical.choose_spec (hAn_cyl n))
      have hAn_eq : ∀ n, An n = {f | ∃ u ∈ Sn n, ∀ i : In n, f i.1 = u i} :=
        fun n => Classical.choose_spec (Classical.choose_spec (hAn_cyl n))
      let I : Finset ℤ := (Finset.range N).biUnion In
      let S : Finset (I → Fin 3) :=
        Finset.univ.filter fun u : I → Fin 3 =>
          ∃ n, ∃ hn : n ∈ Finset.range N,
            (fun i : In n => u ⟨i.1, Finset.mem_biUnion.mpr ⟨n, hn, i.2⟩⟩) ∈ Sn n
      let A : Set (ℤ → Fin 3) := ⋃ n ∈ Finset.range N, An n
      have hA_eq : A = {f | ∃ u ∈ S, ∀ i : I, f i.1 = u i} := by
        ext f
        simp only [A, Set.mem_iUnion, Set.mem_ofPred_eq, S, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro ⟨n, hn, hf⟩
          rw [hAn_eq n] at hf
          rcases hf with ⟨v, hv, hfv⟩
          refine ⟨fun i => f i.1, ⟨n, hn, ?_⟩, fun _ => rfl⟩
          have hveq : (fun i : In n => f i.1) = v := funext fun i => hfv i
          simpa [hveq] using hv
        · rintro ⟨u, ⟨n, hn, hu⟩, hfu⟩
          refine ⟨n, hn, ?_⟩
          rw [hAn_eq n]
          exact ⟨_, hu, fun i => hfu ⟨i.1, Finset.mem_biUnion.mpr ⟨n, hn, i.2⟩⟩⟩
      have hA_cyl : IsCylinder A := ⟨I, S, hA_eq⟩
      refine ⟨A, hA_cyl, isCylinder_measurable hA_cyl, ?_⟩
      have hsub : symmDiff (⋃ n, fn n) A ⊆
          ((⋃ n, fn n) \ U N) ∪ (⋃ n ∈ Finset.range N, symmDiff (fn n) (An n)) := by
        intro f hf
        rcases hf with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · by_cases hfU : f ∈ U N
          · right
            simp only [U, Set.mem_iUnion, Finset.mem_range] at hfU
            rcases hfU with ⟨n, hn, hfn⟩
            refine Set.mem_biUnion (Finset.mem_range.mpr hn) ?_
            exact Or.inl ⟨hfn, fun hfa => h2 (Set.mem_biUnion (Finset.mem_range.mpr hn) hfa)⟩
          · exact Or.inl ⟨h1, hfU⟩
        · right
          simp only [A, Set.mem_iUnion, Finset.mem_range] at h1
          rcases h1 with ⟨n, hn, hfn⟩
          refine Set.mem_biUnion (Finset.mem_range.mpr hn) ?_
          exact Or.inr ⟨hfn, fun hfb => h2 (Set.mem_iUnion.mpr ⟨n, hfb⟩)⟩
      have hsum_bound : ∀ m : ℕ, 0 < m →
          ∑ n ∈ Finset.range m, μ₀ (symmDiff (fn n) (An n)) < (m : ℝ≥0∞) * δ := by
        intro m hm
        induction m with
        | zero => omega
        | succ m ih_m =>
          by_cases hm0 : m = 0
          · subst hm0; simp [hAn_lt 0]
          · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
            have hprev := ih_m hm_pos
            have hm_ne_top : (m : ℝ≥0∞) * δ ≠ ⊤ :=
              ENNReal.mul_ne_top (ENNReal.natCast_ne_top m) hδ_ne_top
            rw [Finset.sum_range_succ]
            calc
              (∑ n ∈ Finset.range m, μ₀ (symmDiff (fn n) (An n))) + μ₀ (symmDiff (fn m) (An m))
                  ≤ (m : ℝ≥0∞) * δ + μ₀ (symmDiff (fn m) (An m)) :=
                    add_le_add (le_of_lt hprev) le_rfl
              _ < (m : ℝ≥0∞) * δ + δ := ENNReal.add_lt_add_left hm_ne_top (hAn_lt m)
              _ = ((m + 1 : ℕ) : ℝ≥0∞) * δ := by push_cast; ring
      have hsum_lt : ∑ n ∈ Finset.range N, μ₀ (symmDiff (fn n) (An n)) < ε / 2 :=
        lt_of_lt_of_eq (hsum_bound N hNpos) hN_mul_δ
      calc
        μ₀ (symmDiff (⋃ n, fn n) A)
            ≤ μ₀ (((⋃ n, fn n) \ U N) ∪ (⋃ n ∈ Finset.range N, symmDiff (fn n) (An n))) :=
              measure_mono hsub
        _ ≤ μ₀ ((⋃ n, fn n) \ U N) + μ₀ (⋃ n ∈ Finset.range N, symmDiff (fn n) (An n)) :=
              measure_union_le _ _
        _ ≤ μ₀ ((⋃ n, fn n) \ U N) + ∑ n ∈ Finset.range N, μ₀ (symmDiff (fn n) (An n)) :=
              add_le_add le_rfl (measure_biUnion_finset_le _ _)
        _ ≤ ε / 2 + ∑ n ∈ Finset.range N, μ₀ (symmDiff (fn n) (An n)) :=
              add_le_add (le_of_lt hdiff_tail) le_rfl
        _ < ε / 2 + ε / 2 := ENNReal.add_lt_add_left hε2_ne_top hsum_lt
        _ = ε := ENNReal.add_halves ε

private lemma ν₀_singleton (a : Fin 3) : ν₀ ({a} : Set (Fin 3)) = 1 / 3 := by
  rw [ν₀, Measure.smul_apply, smul_eq_mul, ← Finset.coe_singleton, count_finset_fin3]
  simp

private lemma measure_elem_cylinder (I : Finset ℤ) (u : I → Fin 3) :
    μ₀ {f | ∀ i : I, f i.1 = u i} = (1 / 3 : ℝ≥0∞) ^ I.card := by
  have := isProb_ν₀
  classical
  let t : ℤ → Set (Fin 3) := fun k => if hk : k ∈ I then {u ⟨k, hk⟩} else Set.univ
  have heq : {f : ℤ → Fin 3 | ∀ i : I, f i.1 = u i} = Set.pi (I : Set ℤ) t := by
    ext f
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, t]
    exact ⟨fun h k hk => by simp [hk, h ⟨k, hk⟩], fun h i => by simpa [i.2] using h i.1 i.2⟩
  rw [heq, μ₀, Measure.infinitePi_pi (fun _ => ν₀) fun _ _ => MeasurableSet.of_discrete]
  have hprod : ∏ i ∈ I, ν₀ (t i) = ∏ _i ∈ I, (1 / 3 : ℝ≥0∞) := by
    refine Finset.prod_congr rfl fun i hi => ?_
    simp [t, hi, ν₀_singleton]
  rw [hprod, Finset.prod_const]

private lemma measure_cylinder (I : Finset ℤ) (S : Finset (I → Fin 3)) :
    μ₀ {f | ∃ u ∈ S, ∀ i : I, f i.1 = u i} = (S.card : ℝ≥0∞) * (1 / 3 : ℝ≥0∞) ^ I.card := by
  have heq : {f : ℤ → Fin 3 | ∃ u ∈ S, ∀ i : I, f i.1 = u i} =
      ⋃ u ∈ S, {f | ∀ i : I, f i.1 = u i} := by ext f; simp
  have h1 : ∀ u ∈ S, μ₀ {f | ∀ i : I, f i.1 = u i} = (1 / 3 : ℝ≥0∞) ^ I.card :=
    fun u _ => measure_elem_cylinder I u
  rw [heq, measure_biUnion_finset _ _, Finset.sum_congr rfl h1, Finset.sum_const, nsmul_eq_mul]
  · intro u _ v _ huv
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    intro f hfu hfv
    exact huv (funext fun i => (hfu i).symm.trans (hfv i))
  · intro u _
    have heq2 : {f : ℤ → Fin 3 | ∀ i : I, f i.1 = u i} =
        ⋂ i : I, (fun f : ℤ → Fin 3 => f i.1) ⁻¹' {u i} := by ext f; simp
    rw [heq2]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply i.1) (measurableSet_singleton (u i))

private lemma shiftPiEquiv_iterate_apply (k : ℕ) (f : ℤ → Fin 3) (m : ℤ) :
    (shiftPiEquiv^[k] f) m = f (m + k) := by
  induction k generalizing m with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    change (shiftPiEquiv^[k] f) (m + 1) = f (m + ((k + 1 : ℕ) : ℤ))
    rw [ih]
    congr 1; push_cast; ring

private lemma measure_cylinder_inter_shift (I₁ : Finset ℤ) (S₁ : Finset (I₁ → Fin 3))
    (I₂ : Finset ℤ) (S₂ : Finset (I₂ → Fin 3)) :
    ∃ k : ℕ, μ₀ ({f | ∃ u ∈ S₁, ∀ i : I₁, f i.1 = u i} ∩
        shiftPiEquiv^[k] ⁻¹' {f | ∃ v ∈ S₂, ∀ j : I₂, f j.1 = v j}) =
      μ₀ {f | ∃ u ∈ S₁, ∀ i : I₁, f i.1 = u i} *
      μ₀ {f | ∃ v ∈ S₂, ∀ j : I₂, f j.1 = v j} := by
  have := isProb_ν₀
  classical
  let k : ℕ := (I₁.sum Int.natAbs) + (I₂.sum Int.natAbs) + 1
  have hk_disj : Disjoint I₁ (I₂.image (· + (k : ℤ))) := by
    rw [Finset.disjoint_left]
    intro x hx₁ hx₂
    rw [Finset.mem_image] at hx₂
    rcases hx₂ with ⟨j, hj₂, rfl⟩
    have hle₁ : (j + (k : ℤ)).natAbs ≤ I₁.sum Int.natAbs :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hx₁
    have hle₂ : j.natAbs ≤ I₂.sum Int.natAbs :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hj₂
    omega
  refine ⟨k, ?_⟩
  let cyl1 : (I₁ → Fin 3) → Set (ℤ → Fin 3) := fun u => {f | ∀ i : I₁, f i.1 = u i}
  let cyl2 : (I₂ → Fin 3) → Set (ℤ → Fin 3) := fun v => {f | ∀ j : I₂, f j.1 = v j}
  have hinter_eq : ({f | ∃ u ∈ S₁, ∀ i : I₁, f i.1 = u i} ∩
      shiftPiEquiv^[k] ⁻¹' {f | ∃ v ∈ S₂, ∀ j : I₂, f j.1 = v j}) =
      ⋃ p ∈ S₁ ×ˢ S₂, cyl1 p.1 ∩ shiftPiEquiv^[k] ⁻¹' cyl2 p.2 := by
    ext f
    simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, Set.mem_iUnion,
      Finset.mem_product, cyl1, cyl2]
    exact ⟨fun ⟨⟨u, hu, hfu⟩, ⟨v, hv, hfv⟩⟩ => ⟨(u, v), ⟨hu, hv⟩, hfu, hfv⟩,
           fun ⟨⟨u, v⟩, ⟨hu, hv⟩, hfu, hfv⟩ => ⟨⟨u, hu, hfu⟩, ⟨v, hv, hfv⟩⟩⟩
  have hterm : ∀ u : I₁ → Fin 3, ∀ v : I₂ → Fin 3,
      μ₀ (cyl1 u ∩ shiftPiEquiv^[k] ⁻¹' cyl2 v) =
        (1 / 3 : ℝ≥0∞) ^ I₁.card * (1 / 3 : ℝ≥0∞) ^ I₂.card := by
    intro u v
    let t : ℤ → Set (Fin 3) := fun x =>
      if hx₁ : x ∈ I₁ then {u ⟨x, hx₁⟩}
      else if hx₂ : x - (k : ℤ) ∈ I₂ then {v ⟨x - (k : ℤ), hx₂⟩}
      else Set.univ
    have heq : cyl1 u ∩ shiftPiEquiv^[k] ⁻¹' cyl2 v =
        Set.pi ((I₁ ∪ I₂.image (· + (k : ℤ)) : Finset ℤ) : Set ℤ) t := by
      ext f
      simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_ofPred_eq, cyl1, cyl2,
        Set.mem_pi, Finset.mem_coe, Finset.mem_union, Finset.mem_image,
        shiftPiEquiv_iterate_apply]
      constructor
      · rintro ⟨hu, hv⟩ x hx
        rcases hx with hx₁ | ⟨j, hj₂, rfl⟩
        · simp [t, hx₁, hu ⟨x, hx₁⟩]
        · have hx₁ : j + (k : ℤ) ∉ I₁ := fun hin =>
            Finset.disjoint_left.mp hk_disj hin (Finset.mem_image.mpr ⟨j, hj₂, rfl⟩)
          have hsub : j + (k : ℤ) - (k : ℤ) = j := by ring
          simp only [t, dif_neg hx₁]
          rw [dif_pos (by rw [hsub]; exact hj₂)]
          have hveq : (⟨j + (k : ℤ) - (k : ℤ), by rw [hsub]; exact hj₂⟩ : I₂) = ⟨j, hj₂⟩ :=
            Subtype.ext hsub
          rw [hveq, Set.mem_singleton_iff]
          exact hv ⟨j, hj₂⟩
      · intro h
        refine ⟨fun i => ?_, fun j => ?_⟩
        · have hi := h i.1 (Or.inl i.2)
          simpa [t, i.2] using hi
        · have hj := h (j.1 + (k : ℤ)) (Or.inr ⟨j.1, j.2, rfl⟩)
          have hj₁ : j.1 + (k : ℤ) ∉ I₁ := fun hin =>
            Finset.disjoint_left.mp hk_disj hin (Finset.mem_image.mpr ⟨j.1, j.2, rfl⟩)
          have hsub : j.1 + (k : ℤ) - (k : ℤ) = j.1 := by ring
          simp only [t, dif_neg hj₁] at hj
          rw [dif_pos (by rw [hsub]; exact j.2)] at hj
          have hveq : (⟨j.1 + (k : ℤ) - (k : ℤ), by rw [hsub]; exact j.2⟩ : I₂) = j :=
            Subtype.ext hsub
          rw [hveq, Set.mem_singleton_iff] at hj
          exact hj
    rw [heq, μ₀, Measure.infinitePi_pi (fun _ => ν₀) fun _ _ => MeasurableSet.of_discrete,
      Finset.prod_union hk_disj, Finset.prod_image (fun a _ b _ hab => by omega)]
    have hprod1 : ∏ x ∈ I₁, ν₀ (t x) = (1 / 3 : ℝ≥0∞) ^ I₁.card := by
      have : ∏ x ∈ I₁, ν₀ (t x) = ∏ _x ∈ I₁, (1 / 3 : ℝ≥0∞) := by
        refine Finset.prod_congr rfl fun x hx => ?_
        simp [t, hx, ν₀_singleton]
      rw [this, Finset.prod_const]
    have hprod2 : ∏ j ∈ I₂, ν₀ (t (j + (k : ℤ))) = (1 / 3 : ℝ≥0∞) ^ I₂.card := by
      have : ∏ j ∈ I₂, ν₀ (t (j + (k : ℤ))) = ∏ _j ∈ I₂, (1 / 3 : ℝ≥0∞) := by
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj₁ : j + (k : ℤ) ∉ I₁ := fun hin =>
          Finset.disjoint_left.mp hk_disj hin (Finset.mem_image.mpr ⟨j, hj, rfl⟩)
        have hsub : j + (k : ℤ) - (k : ℤ) = j := by ring
        simp only [t, dif_neg hj₁]
        rw [dif_pos (by rw [hsub]; exact hj), ν₀_singleton]
      rw [this, Finset.prod_const]
    rw [hprod1, hprod2]
  have hmeas_cyl1 : ∀ u : I₁ → Fin 3, MeasurableSet (cyl1 u) := fun u => by
    have heq2 : cyl1 u = ⋂ i : I₁, (fun f : ℤ → Fin 3 => f i.1) ⁻¹' {u i} := by
      ext f; simp [cyl1]
    rw [heq2]
    exact MeasurableSet.iInter fun i =>
      (measurable_pi_apply i.1) (measurableSet_singleton (u i))
  have hmeas_cyl2 : ∀ v : I₂ → Fin 3, MeasurableSet (cyl2 v) := fun v => by
    have heq2 : cyl2 v = ⋂ j : I₂, (fun f : ℤ → Fin 3 => f j.1) ⁻¹' {v j} := by
      ext f; simp [cyl2]
    rw [heq2]
    exact MeasurableSet.iInter fun j =>
      (measurable_pi_apply j.1) (measurableSet_singleton (v j))
  have hm_shiftk : Measurable (shiftPiEquiv^[k] : (ℤ → Fin 3) → (ℤ → Fin 3)) :=
    (measurePreserving_shiftPi.iterate k).measurable
  rw [hinter_eq, measure_biUnion_finset]
  · simp_rw [hterm _ _, Finset.sum_const, Finset.card_product, nsmul_eq_mul,
      measure_cylinder]
    push_cast
    ring
  · intro p₁ _ p₂ _ hp
    dsimp [Function.onFun]
    rw [Set.disjoint_left]
    rintro f ⟨hf1₁, hf1₂⟩ ⟨hf2₁, hf2₂⟩
    have hu : p₁.1 = p₂.1 := funext fun i => (hf1₁ i).symm.trans (hf2₁ i)
    have hv : p₁.2 = p₂.2 := funext fun j => (hf1₂ j).symm.trans (hf2₂ j)
    exact hp (Prod.ext hu hv)
  · intro p _
    exact (hmeas_cyl1 p.1).inter (hm_shiftk (hmeas_cyl2 p.2))

private lemma abs_toReal_sub_le_symmDiff {α : Type*} [MeasurableSpace α] (m : Measure α)
    [IsProbabilityMeasure m] (X Y : Set α) :
    |(m X).toReal - (m Y).toReal| ≤ (m (symmDiff X Y)).toReal := by
  classical
  have hXY : X ⊆ Y ∪ symmDiff X Y := fun x hx =>
    if hy : x ∈ Y then Or.inl hy else Or.inr (Or.inl ⟨hx, hy⟩)
  have hYX : Y ⊆ X ∪ symmDiff X Y := fun x hx =>
    if hx' : x ∈ X then Or.inl hx' else Or.inr (Or.inr ⟨hx, hx'⟩)
  have hmXY : (m X).toReal ≤ (m Y).toReal + (m (symmDiff X Y)).toReal := by
    have hle : m X ≤ m Y + m (symmDiff X Y) :=
      (measure_mono hXY).trans (measure_union_le Y _)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top m _, measure_ne_top m _⟩) hle
    rwa [ENNReal.toReal_add (measure_ne_top m _) (measure_ne_top m _)] at this
  have hmYX : (m Y).toReal ≤ (m X).toReal + (m (symmDiff X Y)).toReal := by
    have hle : m Y ≤ m X + m (symmDiff X Y) :=
      (measure_mono hYX).trans (measure_union_le X _)
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨measure_ne_top m _, measure_ne_top m _⟩) hle
    rwa [ENNReal.toReal_add (measure_ne_top m _) (measure_ne_top m _)] at this
  exact abs_sub_le_iff.mpr ⟨by linarith, by linarith⟩

private lemma ergodic_shiftPi : Ergodic shiftPiEquiv μ₀ := by
  have := isProb_μ₀
  have hp : PreErgodic shiftPiEquiv μ₀ := by
    refine ⟨fun E hE hinv => ?_⟩
    have hinv_k : ∀ k : ℕ, shiftPiEquiv^[k] ⁻¹' E = E := by
      intro k
      induction k with
      | zero => rfl
      | succ k ih =>
        rw [Function.iterate_succ', Set.preimage_comp, hinv, ih]
    let p : ℝ := (μ₀ E).toReal
    have hp0 : 0 ≤ p := ENNReal.toReal_nonneg
    have hp1 : p ≤ 1 := by
      have hle : μ₀ E ≤ 1 := by simpa [measure_univ] using measure_mono (μ := μ₀) (Set.subset_univ E)
      simpa using ENNReal.toReal_mono (by norm_num) hle
    have hdiff_zero : ∀ ε : ℝ, 0 < ε → |p - p * p| < ε := by
      intro ε hε
      let δ : ℝ≥0∞ := ENNReal.ofReal (ε / 4)
      have hδ : 0 < δ := ENNReal.ofReal_pos.mpr (by linarith)
      obtain ⟨A, ⟨I, S, rfl⟩, hA_meas, hsym⟩ := cylinder_approx E hE δ hδ
      let Aset : Set (ℤ → Fin 3) := {f | ∃ u ∈ S, ∀ i : I, f i.1 = u i}
      change MeasurableSet Aset at hA_meas
      change μ₀ (symmDiff E Aset) < δ at hsym
      obtain ⟨k, hk⟩ := measure_cylinder_inter_shift I S I S
      have hsym_real : (μ₀ (symmDiff E Aset)).toReal < ε / 4 := by
        have hlt := ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hsym
        simpa [δ, ENNReal.toReal_ofReal (by linarith : 0 ≤ ε / 4)] using hlt
      let q : ℝ := (μ₀ Aset).toReal
      have hq0 : 0 ≤ q := ENNReal.toReal_nonneg
      have hq1 : q ≤ 1 := by
        have hle : μ₀ Aset ≤ 1 := by
          simpa [measure_univ] using measure_mono (μ := μ₀) (Set.subset_univ Aset)
        simpa using ENNReal.toReal_mono (by norm_num) hle
      have hpq : |p - q| < ε / 4 :=
        lt_of_le_of_lt (abs_toReal_sub_le_symmDiff μ₀ E Aset) hsym_real
      have hsub_inter : symmDiff (E ∩ shiftPiEquiv^[k] ⁻¹' E) (Aset ∩ shiftPiEquiv^[k] ⁻¹' Aset) ⊆
          symmDiff E Aset ∪ shiftPiEquiv^[k] ⁻¹' (symmDiff E Aset) := by
        intro f hf
        rcases hf with ⟨⟨hfE, hfEk⟩, hfnot⟩ | ⟨⟨hfA, hfAk⟩, hfnot⟩
        · by_cases hA : f ∈ Aset
          · right
            exact Or.inl ⟨hfEk, fun hAk => hfnot ⟨hA, hAk⟩⟩
          · exact Or.inl (Or.inl ⟨hfE, hA⟩)
        · by_cases hE_f : f ∈ E
          · right
            exact Or.inr ⟨hfAk, fun hEk => hfnot ⟨hE_f, hEk⟩⟩
          · exact Or.inl (Or.inr ⟨hfA, hE_f⟩)
      have hpre_sym : μ₀ (shiftPiEquiv^[k] ⁻¹' symmDiff E Aset) = μ₀ (symmDiff E Aset) :=
        (measurePreserving_shiftPi.iterate k).measure_preimage
          (MeasurableSet.symmDiff hE hA_meas).nullMeasurableSet
      have hinter_sym : (μ₀ (symmDiff (E ∩ shiftPiEquiv^[k] ⁻¹' E)
          (Aset ∩ shiftPiEquiv^[k] ⁻¹' Aset))).toReal < ε / 2 := by
        have hle : μ₀ (symmDiff (E ∩ shiftPiEquiv^[k] ⁻¹' E) (Aset ∩ shiftPiEquiv^[k] ⁻¹' Aset)) ≤
            μ₀ (symmDiff E Aset) + μ₀ (symmDiff E Aset) := by
          calc
            μ₀ (symmDiff (E ∩ shiftPiEquiv^[k] ⁻¹' E) (Aset ∩ shiftPiEquiv^[k] ⁻¹' Aset))
                ≤ μ₀ (symmDiff E Aset ∪ shiftPiEquiv^[k] ⁻¹' (symmDiff E Aset)) :=
                  measure_mono hsub_inter
            _ ≤ μ₀ (symmDiff E Aset) + μ₀ (shiftPiEquiv^[k] ⁻¹' (symmDiff E Aset)) :=
                  measure_union_le _ _
            _ = μ₀ (symmDiff E Aset) + μ₀ (symmDiff E Aset) := by rw [hpre_sym]
        have hle_real := ENNReal.toReal_mono
          (ENNReal.add_ne_top.mpr ⟨measure_ne_top μ₀ _, measure_ne_top μ₀ _⟩) hle
        rw [ENNReal.toReal_add (measure_ne_top μ₀ _) (measure_ne_top μ₀ _)] at hle_real
        linarith
      have hEk_eq : E ∩ shiftPiEquiv^[k] ⁻¹' E = E := by
        rw [hinv_k k, Set.inter_self]
      have hpqq : |p - q * q| < ε / 2 := by
        have h1 : (μ₀ (E ∩ shiftPiEquiv^[k] ⁻¹' E)).toReal = p := by rw [hEk_eq]
        have h2 : (μ₀ (Aset ∩ shiftPiEquiv^[k] ⁻¹' Aset)).toReal = q * q := by
          rw [hk, ENNReal.toReal_mul]
        rw [← h1, ← h2]
        exact lt_of_le_of_lt (abs_toReal_sub_le_symmDiff μ₀ _ _) hinter_sym
      have hqqpp : |q * q - p * p| < ε / 2 := by
        have hfac : q * q - p * p = (q - p) * (q + p) := by ring
        rw [hfac, abs_mul]
        have hqp : |q - p| = |p - q| := abs_sub_comm q p
        have hsum2 : |q + p| ≤ 2 := by
          rw [abs_of_nonneg (by linarith)]
          linarith
        calc
          |q - p| * |q + p| ≤ |q - p| * 2 := mul_le_mul_of_nonneg_left hsum2 (abs_nonneg _)
          _ < (ε / 4) * 2 := by rw [hqp]; linarith
          _ = ε / 2 := by ring
      calc
        |p - p * p| = |(p - q * q) + (q * q - p * p)| := by ring_nf
        _ ≤ |p - q * q| + |q * q - p * p| := abs_add_le _ _
        _ < ε / 2 + ε / 2 := add_lt_add hpqq hqqpp
        _ = ε := by ring
    have hp_eq : p - p * p = 0 := by
      by_contra hne
      exact absurd (hdiff_zero |p - p * p| (abs_pos.mpr hne)) (lt_irrefl _)
    have hp_cases : p = 0 ∨ p = 1 := by
      have : p * (1 - p) = 0 := by linarith
      rcases mul_eq_zero.mp this with h0 | h1
      · exact Or.inl h0
      · exact Or.inr (by linarith)
    rw [Filter.eventuallyConst_set, ae_iff, ae_iff]
    rcases hp_cases with h0 | h1
    · right
      have hnot_eq : {a : ℤ → Fin 3 | ¬ a ∉ E} = E := by ext a; simp
      rw [hnot_eq]
      exact (ENNReal.toReal_eq_zero_iff (μ₀ E)).mp h0 |>.resolve_right (measure_ne_top μ₀ E)
    · left
      have hnot_eq : {a : ℤ → Fin 3 | a ∉ E} = Eᶜ := rfl
      rw [hnot_eq]
      have hμE : μ₀ E = 1 := by
        rw [← ENNReal.ofReal_toReal (measure_ne_top μ₀ E)]
        change ENNReal.ofReal p = 1
        rw [h1, ENNReal.ofReal_one]
      have hsum : μ₀ E + μ₀ Eᶜ = 1 := by
        rw [← measure_union disjoint_compl_right hE.compl, Set.union_compl_self, measure_univ]
      rw [hμE] at hsum
      have : μ₀ Eᶜ = 0 := by
        by_contra hc0
        have hpos : (0 : ℝ≥0∞) < μ₀ Eᶜ := pos_iff_ne_zero.mpr hc0
        have : (1 : ℝ≥0∞) < 1 + μ₀ Eᶜ := ENNReal.lt_add_right (by norm_num) hpos.ne'
        rw [hsum] at this
        exact lt_irrefl (1 : ℝ≥0∞) this
      exact this
  exact { toPreErgodic := hp, toMeasurePreserving := measurePreserving_shiftPi }

private lemma measurable_homeoPi : Measurable (homeoPi : (ℤ → Fin 3) → ShiftX) := by
  have := Pi.borelSpace (ι := ℤ) (X := fun _ => Fin 3)
  exact homeoPi.continuous.measurable

private lemma measurable_homeoPi_symm : Measurable (homeoPi.symm : ShiftX → (ℤ → Fin 3)) := by
  have := Pi.borelSpace (ι := ℤ) (X := fun _ => Fin 3)
  exact homeoPi.symm.continuous.measurable

private noncomputable def μ : Measure ShiftX := Measure.map homeoPi μ₀

private lemma isProb_μ : IsProbabilityMeasure μ := by
  have := isProb_μ₀
  exact Measure.isProbabilityMeasure_map measurable_homeoPi.aemeasurable

private lemma measure_eq_homeoPi {S : Set ShiftX} (hS : MeasurableSet S) :
    μ S = μ₀ (homeoPi ⁻¹' S) := by
  rw [μ, Measure.map_apply measurable_homeoPi hS]

private lemma measurePreserving_homeoPi : MeasurePreserving homeoPi μ₀ μ :=
  ⟨measurable_homeoPi, rfl⟩

private lemma measurePreserving_homeoPi_symm : MeasurePreserving homeoPi.symm μ μ₀ := by
  refine ⟨measurable_homeoPi_symm, ?_⟩
  rw [μ, Measure.map_map measurable_homeoPi_symm measurable_homeoPi]
  have hcomp : ((homeoPi.symm : ShiftX → ℤ → Fin 3) ∘ (homeoPi : (ℤ → Fin 3) → ShiftX)) = id := by
    ext f k; rfl
  rw [hcomp, Measure.map_id]

private lemma measurePreserving_T : MeasurePreserving (T : ShiftX → ShiftX) μ μ := by
  have hT_eq : (T : ShiftX → ShiftX) =
      (homeoPi : (ℤ → Fin 3) → ShiftX) ∘ shiftPiEquiv ∘ (homeoPi.symm : ShiftX → (ℤ → Fin 3)) := by
    ext; rfl
  rw [hT_eq]
  exact (measurePreserving_homeoPi.comp measurePreserving_shiftPi).comp
    measurePreserving_homeoPi_symm

private lemma ergodic_T : Ergodic (T : ShiftX → ShiftX) μ := by
  have := isProb_μ₀
  have hp : PreErgodic (T : ShiftX → ShiftX) μ := by
    refine ⟨fun E hE hinv => ?_⟩
    have hinv₀ : shiftPiEquiv ⁻¹' (homeoPi ⁻¹' E) = homeoPi ⁻¹' E := by
      ext f
      change (homeoPi (shiftPiEquiv f)) ∈ E ↔ (homeoPi f) ∈ E
      have hTeq : homeoPi (shiftPiEquiv f) = T (homeoPi f) := rfl
      rw [hTeq]
      change homeoPi f ∈ T ⁻¹' E ↔ homeoPi f ∈ E
      rw [hinv]
    have hev := ergodic_shiftPi.ae_empty_or_univ (measurable_homeoPi hE) hinv₀
    rw [Filter.eventuallyConst_set, ae_iff, ae_iff]
    rcases hev with h0 | huniv
    · right
      have hset : {a : ShiftX | ¬ a ∉ E} = E := by ext a; simp
      rw [hset, measure_eq_homeoPi hE]
      simpa using measure_congr h0
    · left
      have hset : {a : ShiftX | a ∉ E} = Eᶜ := rfl
      rw [hset, measure_eq_homeoPi hE.compl]
      have hμE₀ : μ₀ (homeoPi ⁻¹' E) = 1 := by simpa [measure_univ] using measure_congr huniv
      have hsum : μ₀ (homeoPi ⁻¹' E) + μ₀ (homeoPi ⁻¹' E)ᶜ = 1 := by
        rw [← measure_union disjoint_compl_right (measurable_homeoPi hE).compl,
          Set.union_compl_self, measure_univ]
      rw [hμE₀] at hsum
      by_contra hc0
      have hpos : (0 : ℝ≥0∞) < μ₀ (homeoPi ⁻¹' E)ᶜ := pos_iff_ne_zero.mpr hc0
      have hlt : (1 : ℝ≥0∞) < 1 + μ₀ (homeoPi ⁻¹' E)ᶜ := ENNReal.lt_add_right (by norm_num) hpos.ne'
      rw [hsum] at hlt
      exact lt_irrefl (1 : ℝ≥0∞) hlt
  exact { toPreErgodic := hp, toMeasurePreserving := measurePreserving_T }

private def nbr (a : Fin 3) : Set (Fin 3) :=
  {b : Fin 3 | |((a : ℤ) - (b : ℤ))| ≤ 1}

private lemma one_mem_nbr (a : Fin 3) : (1 : Fin 3) ∈ nbr a := by
  fin_cases a <;> simp [nbr]

private lemma nu_nbr_zero : ν₀ (nbr 0) = 2 / 3 := by
  have hs : nbr 0 = (({0, 1} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext b; fin_cases b <;> simp [nbr]
  have hcard : ({0, 1} : Finset (Fin 3)).card = 2 := by decide
  rw [hs, ν₀, Measure.smul_apply, smul_eq_mul, count_finset_fin3, hcard]
  simp [div_eq_mul_inv, mul_comm]

private lemma nu_nbr_one : ν₀ (nbr 1) = 1 := by
  have hs : nbr 1 = ((Finset.univ : Finset (Fin 3)) : Set (Fin 3)) := by
    ext b; fin_cases b <;> simp [nbr]
  rw [hs, ν₀, Measure.smul_apply, smul_eq_mul, count_finset_fin3, Finset.card_fin]
  norm_num
  exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

private lemma nu_nbr_two : ν₀ (nbr 2) = 2 / 3 := by
  have hs : nbr 2 = (({1, 2} : Finset (Fin 3)) : Set (Fin 3)) := by
    ext b; fin_cases b <;> simp [nbr]
  have hcard : ({1, 2} : Finset (Fin 3)).card = 2 := by decide
  rw [hs, ν₀, Measure.smul_apply, smul_eq_mul, count_finset_fin3, hcard]
  simp [div_eq_mul_inv, mul_comm]

private lemma nu_nbr_ne_zero (a : Fin 3) : ν₀ (nbr a) ≠ 0 := by
  have h012 : ∀ b : Fin 3, b = 0 ∨ b = 1 ∨ b = 2 := by decide
  rcases h012 a with rfl | rfl | rfl
  · rw [nu_nbr_zero]; norm_num
  · rw [nu_nbr_one]; norm_num
  · rw [nu_nbr_two]; norm_num

private lemma nu_nbr_ne_top (a : Fin 3) : ν₀ (nbr a) ≠ ⊤ := by
  have h012 : ∀ b : Fin 3, b = 0 ∨ b = 1 ∨ b = 2 := by decide
  rcases h012 a with rfl | rfl | rfl
  · rw [nu_nbr_zero]; exact ENNReal.div_ne_top (by norm_num) (by norm_num)
  · rw [nu_nbr_one]; norm_num
  · rw [nu_nbr_two]; exact ENNReal.div_ne_top (by norm_num) (by norm_num)

private lemma homeoPi_symm_apply (y : ShiftX) : homeoPi.symm y = y.toFun := rfl

private lemma bowenBall_shift_eq (n : ℕ) (x : ShiftX) :
    {y : ShiftX | ∀ i : ℕ, i < n → dist (T^[i] x) (T^[i] y) < 7 / 4} =
      homeoPi.symm ⁻¹'
        Set.pi (((Finset.range n).image (fun i : ℕ => (i : ℤ)) : Finset ℤ) : Set ℤ)
          (fun k => nbr (x.toFun k)) := by
  ext y
  simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Finset.mem_coe, Finset.mem_image,
    Finset.mem_range]
  constructor
  · intro h k ⟨i, hi, hik⟩
    subst hik
    have hd := (dist_lt_seven_fourths_iff (T^[i] x) (T^[i] y)).mp (h i hi)
    simpa [T_iterate_apply_zero, nbr, homeoPi_symm_apply] using hd
  · intro h i hi
    have hy := h (i : ℤ) ⟨i, hi, rfl⟩
    rw [dist_lt_seven_fourths_iff, T_iterate_apply_zero, T_iterate_apply_zero]
    simpa [nbr, homeoPi_symm_apply] using hy

private lemma isOpen_bowenBall_shift (n : ℕ) (x : ShiftX) :
    IsOpen {y : ShiftX | ∀ i : ℕ, i < n → dist (T^[i] x) (T^[i] y) < 7 / 4} := by
  have heq : {y : ShiftX | ∀ i : ℕ, i < n → dist (T^[i] x) (T^[i] y) < 7 / 4} =
      ⋂ i : Fin n, (T^[i.1]) ⁻¹' Metric.ball (T^[i.1] x) (7 / 4) := by
    ext y
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_preimage, Metric.mem_ball]
    exact ⟨fun h i => by rw [dist_comm]; exact h i.1 i.2,
           fun h i hi => by rw [dist_comm]; exact h ⟨i, hi⟩⟩
  rw [heq]
  exact isOpen_iInter_of_finite fun i =>
    Metric.isOpen_ball.preimage (T.continuous.iterate i.1)

end OMA.S_mo_96538_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_96538.main) := by
  intro hmain
  let := OMA.S_mo_96538_Proof.isProb_μ
  have := OMA.S_mo_96538_Proof.isProb_ν₀
  let Aset : Set OMA.S_mo_96538_Proof.ShiftX := {x | x.toFun 0 = 1}
  have hA_open : IsOpen Aset := by
    change IsOpen ((fun f : ℤ → Fin 3 => f 0) ∘ OMA.S_mo_96538_Proof.homeoPi.symm ⁻¹' {1})
    exact (isOpen_discrete {1}).preimage
      ((continuous_apply 0).comp OMA.S_mo_96538_Proof.homeoPi.symm.continuous)
  have hA_meas : MeasurableSet Aset := hA_open.measurableSet
  have hA_pre : OMA.S_mo_96538_Proof.homeoPi ⁻¹' Aset =
      Set.pi (({0} : Finset ℤ) : Set ℤ) (fun _ => {1}) := by
    ext f; simp [Aset, OMA.S_mo_96538_Proof.homeoPi_apply]
  have hμA : OMA.S_mo_96538_Proof.μ Aset = 1 / 3 := by
    rw [OMA.S_mo_96538_Proof.measure_eq_homeoPi hA_meas, hA_pre, OMA.S_mo_96538_Proof.μ₀,
      Measure.infinitePi_pi (fun _ => OMA.S_mo_96538_Proof.ν₀) fun _ _ => MeasurableSet.of_discrete]
    simp [OMA.S_mo_96538_Proof.ν₀_singleton]
  have hμA_pos : 0 < OMA.S_mo_96538_Proof.μ Aset := by
    rw [hμA]; norm_num
  have htend := hmain OMA.S_mo_96538_Proof.ShiftX OMA.S_mo_96538_Proof.T
    OMA.S_mo_96538_Proof.μ OMA.S_mo_96538_Proof.ergodic_T Aset hA_meas hμA_pos
    (7 / 4) (by norm_num)
  have hf_eq : ∀ n : ℕ, 1 ≤ n → ∀ x : OMA.S_mo_96538_Proof.ShiftX,
      OMA.S_mo_96538.f (⇑OMA.S_mo_96538_Proof.T) OMA.S_mo_96538_Proof.μ Aset (7 / 4) n x =
        if x.toFun 0 = 1 then (1 / 3 : ℝ) else (1 / 2 : ℝ) := by
    intro n hn x
    dsimp only [OMA.S_mo_96538.f, OMA.S_mo_96538.bowenBall]
    let B := {y : OMA.S_mo_96538_Proof.ShiftX |
      ∀ i : ℕ, i < n → dist (OMA.S_mo_96538_Proof.T^[i] x) (OMA.S_mo_96538_Proof.T^[i] y) < 7 / 4}
    have hB_meas : MeasurableSet B := (OMA.S_mo_96538_Proof.isOpen_bowenBall_shift n x).measurableSet
    let S₀ : Finset ℤ := (Finset.range n).image (fun i : ℕ => (i : ℤ))
    have h0S₀ : (0 : ℤ) ∈ S₀ := Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hn, rfl⟩
    let S₁ : Finset ℤ := S₀.erase 0
    have hS₀_eq : S₀ = insert 0 S₁ := (Finset.insert_erase h0S₀).symm
    have h0S₁ : (0 : ℤ) ∉ S₁ := Finset.notMem_erase 0 S₀
    have hB_pre : OMA.S_mo_96538_Proof.homeoPi ⁻¹' B =
        Set.pi (S₀ : Set ℤ) (fun k => OMA.S_mo_96538_Proof.nbr (x.toFun k)) := by
      have hb := OMA.S_mo_96538_Proof.bowenBall_shift_eq n x
      have : OMA.S_mo_96538_Proof.homeoPi ⁻¹' B =
          OMA.S_mo_96538_Proof.homeoPi ⁻¹' (OMA.S_mo_96538_Proof.homeoPi.symm ⁻¹'
            Set.pi (S₀ : Set ℤ) (fun k => OMA.S_mo_96538_Proof.nbr (x.toFun k))) := by
        rw [← hb]
      rw [this]
      ext f; rfl
    have hAB_pre : OMA.S_mo_96538_Proof.homeoPi ⁻¹' (Aset ∩ B) =
        Set.pi (S₀ : Set ℤ) (fun k => if k = 0 then {1} else OMA.S_mo_96538_Proof.nbr (x.toFun k)) := by
      ext f
      simp only [Set.mem_preimage, Set.mem_inter_iff, Set.mem_pi, Finset.mem_coe]
      have hfB : OMA.S_mo_96538_Proof.homeoPi f ∈ B ↔
          ∀ k ∈ S₀, f k ∈ OMA.S_mo_96538_Proof.nbr (x.toFun k) := by
        have := congrArg (f ∈ ·) hB_pre
        simpa [Set.mem_preimage, Set.mem_pi, Finset.mem_coe] using this
      rw [hfB]
      constructor
      · rintro ⟨hfA, hfB'⟩ k hk
        by_cases hk0 : k = 0
        · subst hk0
          simpa [Aset, OMA.S_mo_96538_Proof.homeoPi_apply] using hfA
        · simp [hk0, hfB' k hk]
      · intro h
        refine ⟨?_, fun k hk => ?_⟩
        · have h0 := h 0 h0S₀
          simpa [Aset, OMA.S_mo_96538_Proof.homeoPi_apply] using h0
        · have hf0 : f 0 = 1 := by
            have h0 := h 0 h0S₀
            simpa [Aset, OMA.S_mo_96538_Proof.homeoPi_apply] using h0
          by_cases hk0 : k = 0
          · subst hk0
            rw [hf0]
            exact OMA.S_mo_96538_Proof.one_mem_nbr (x.toFun 0)
          · have hk' := h k hk
            simpa [hk0] using hk'
    have hμB : OMA.S_mo_96538_Proof.μ B =
        OMA.S_mo_96538_Proof.ν₀ (OMA.S_mo_96538_Proof.nbr (x.toFun 0)) *
          ∏ k ∈ S₁, OMA.S_mo_96538_Proof.ν₀ (OMA.S_mo_96538_Proof.nbr (x.toFun k)) := by
      rw [OMA.S_mo_96538_Proof.measure_eq_homeoPi hB_meas, hB_pre, OMA.S_mo_96538_Proof.μ₀,
        Measure.infinitePi_pi (fun _ => OMA.S_mo_96538_Proof.ν₀) fun _ _ => MeasurableSet.of_discrete,
        hS₀_eq, Finset.prod_insert h0S₁]
    have hμAB : OMA.S_mo_96538_Proof.μ (Aset ∩ B) =
        (1 / 3 : ℝ≥0∞) *
          ∏ k ∈ S₁, OMA.S_mo_96538_Proof.ν₀ (OMA.S_mo_96538_Proof.nbr (x.toFun k)) := by
      rw [OMA.S_mo_96538_Proof.measure_eq_homeoPi (hA_meas.inter hB_meas), hAB_pre,
        OMA.S_mo_96538_Proof.μ₀,
        Measure.infinitePi_pi (fun _ => OMA.S_mo_96538_Proof.ν₀) fun _ _ => MeasurableSet.of_discrete,
        hS₀_eq, Finset.prod_insert h0S₁]
      simp only [ite_true, OMA.S_mo_96538_Proof.ν₀_singleton]
      congr 1
      refine Finset.prod_congr rfl fun k hk => ?_
      have hk0 : k ≠ 0 := fun h => h0S₁ (h ▸ hk)
      simp [hk0]
    let P : ℝ≥0∞ := ∏ k ∈ S₁, OMA.S_mo_96538_Proof.ν₀ (OMA.S_mo_96538_Proof.nbr (x.toFun k))
    have hP_ne0 : P ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun k _ => OMA.S_mo_96538_Proof.nu_nbr_ne_zero (x.toFun k)
    have hP_ne_top : P ≠ ⊤ :=
      ENNReal.prod_ne_top fun k _ => OMA.S_mo_96538_Proof.nu_nbr_ne_top (x.toFun k)
    have hP_pos : 0 < P.toReal := ENNReal.toReal_pos hP_ne0 hP_ne_top
    change (OMA.S_mo_96538_Proof.μ (Aset ∩ B)).toReal / (OMA.S_mo_96538_Proof.μ B).toReal = _
    rw [hμAB, hμB, ENNReal.toReal_mul, ENNReal.toReal_mul]
    change ((1 / 3 : ℝ≥0∞).toReal * P.toReal) /
        ((OMA.S_mo_96538_Proof.ν₀ (OMA.S_mo_96538_Proof.nbr (x.toFun 0))).toReal * P.toReal) = _
    rw [mul_div_mul_right _ _ hP_pos.ne']
    have h012 : ∀ a : Fin 3, a = 0 ∨ a = 1 ∨ a = 2 := by decide
    rcases h012 (x.toFun 0) with h0 | h1 | h2
    · have hne : x.toFun 0 ≠ 1 := by rw [h0]; decide
      rw [if_neg hne, h0, OMA.S_mo_96538_Proof.nu_nbr_zero]
      simp [ENNReal.toReal_div]
      norm_num
    · rw [if_pos h1, h1, OMA.S_mo_96538_Proof.nu_nbr_one]
      simp
    · have hne : x.toFun 0 ≠ 1 := by rw [h2]; decide
      rw [if_neg hne, h2, OMA.S_mo_96538_Proof.nu_nbr_two]
      simp [ENNReal.toReal_div]
      norm_num
  have hint_eq : ∀ n : ℕ, 1 ≤ n →
      ∫ x, OMA.S_mo_96538.f (⇑OMA.S_mo_96538_Proof.T) OMA.S_mo_96538_Proof.μ Aset (7 / 4) n x
        ∂OMA.S_mo_96538_Proof.μ = (4 / 9 : ℝ) := by
    intro n hn
    have hfun : (fun x => OMA.S_mo_96538.f (⇑OMA.S_mo_96538_Proof.T)
          OMA.S_mo_96538_Proof.μ Aset (7 / 4) n x) =
        fun x => Aset.indicator (fun _ => (1 / 3 : ℝ)) x +
          Asetᶜ.indicator (fun _ => (1 / 2 : ℝ)) x := by
      ext x
      rw [hf_eq n hn x]
      simp only [Set.indicator_apply, Set.mem_compl_iff]
      by_cases hx : x ∈ Aset
      · have hx0 : x.toFun 0 = 1 := hx
        simp [hx, hx0]
      · have hx0 : x.toFun 0 ≠ 1 := hx
        simp [hx, hx0]
    rw [hfun, integral_add]
    · rw [integral_indicator_const _ hA_meas, integral_indicator_const _ hA_meas.compl,
        smul_eq_mul, smul_eq_mul]
      have hsum : OMA.S_mo_96538_Proof.μ Aset + OMA.S_mo_96538_Proof.μ Asetᶜ = 1 := by
        rw [← measure_union disjoint_compl_right hA_meas.compl, Set.union_compl_self, measure_univ]
      have hsum_r := congrArg ENNReal.toReal hsum
      rw [ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _), hμA] at hsum_r
      simp at hsum_r
      have hμA_r : (OMA.S_mo_96538_Proof.μ Aset).toReal = 1 / 3 := by rw [hμA]; simp
      have hμAc_r : (OMA.S_mo_96538_Proof.μ Asetᶜ).toReal = 2 / 3 := by linarith
      change (OMA.S_mo_96538_Proof.μ Aset).toReal * (1 / 3) +
          (OMA.S_mo_96538_Proof.μ Asetᶜ).toReal * (1 / 2) = 4 / 9
      rw [hμA_r, hμAc_r]
      norm_num
    · exact (integrable_const (1 / 3 : ℝ)).indicator hA_meas
    · exact (integrable_const (1 / 2 : ℝ)).indicator hA_meas.compl
  have hμA_real : (OMA.S_mo_96538_Proof.μ Aset).toReal = 1 / 3 := by
    rw [hμA]; simp
  have htend_const : Filter.Tendsto (fun _ : ℕ => (4 / 9 : ℝ)) Filter.atTop (nhds (1 / 3 : ℝ)) := by
    rw [← hμA_real]
    refine htend.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with n hn
    exact hint_eq n hn
  rw [tendsto_const_nhds_iff] at htend_const
  norm_num at htend_const
