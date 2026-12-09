import OMAStatements.S_arxiv_1808_10121

/-!
# A Divergent Random Walk on Stairs

Source: https://arxiv.org/abs/1808.10121
Credit: @tbarton16

The conjecture asks for a single deterministic, nondecreasing sequence of
finite real parameters, all at least 8 and tending to infinity, such that
the stair walk starting at (1, 1) diverges to infinity with probability one.

The stair consists of (j, j) and (j + 1, j) for j = 1, 2, … .
These points have indices 2 * (j - 1) and 2 * (j - 1) + 1, respectively.
Time starts at 0, and `a t` is the parameter for the update from time t
to time t + 1.

With parameter b, the walk chooses the first coordinate at a diagonal
state and the second coordinate at an off-diagonal state with probability
1/2 + 4/b. It chooses the other coordinate with probability 1/2 - 4/b.
The chosen coordinate is resampled from the target distribution conditional
on the unchanged coordinate. The target assigns weight 1/j² to each point
with second coordinate j. In particular, resampling the second coordinate
at (1, 1) leaves the state unchanged.

The path law is specified by its initial state and the probabilities of
finite histories: extending a history by one state multiplies its
probability by the corresponding one-step transition probability.
Divergence means that almost every path eventually stays at or above
each given stair index.
-/

namespace Src.S_arxiv_1808_10121

open Filter MeasureTheory ProbabilityTheory

noncomputable def resampleSecond (j l : ℕ) : ℝ :=
  (j : ℝ) ^ 2 / ((j : ℝ) ^ 2 + (l : ℝ) ^ 2)

noncomputable def upFraction (k : ℕ) : ℝ :=
  if k % 2 = 0 then 1 / 2 else resampleSecond (k / 2 + 1) (k / 2 + 2)

noncomputable def downFraction (k : ℕ) : ℝ :=
  if k = 0 then 0
  else if k % 2 = 0 then resampleSecond (k / 2 + 1) (k / 2) else 1 / 2

noncomputable def stairRow (b : ℝ) (k : ℕ) : Measure ℕ :=
  let pUp := (1 / 2 + 4 / b) * upFraction k
  let pDown := (1 / 2 - 4 / b) * downFraction k
  ENNReal.ofReal pUp • Measure.dirac (k + 1) +
    ENNReal.ofReal pDown • Measure.dirac (k - 1) +
    ENNReal.ofReal (1 - (pUp + pDown)) • Measure.dirac k

noncomputable def stairKernel (b : ℝ) : Kernel ℕ ℕ where
  toFun := stairRow b
  measurable' := measurable_of_countable (stairRow b)

def historyCylinder (x : ℕ → ℕ) (n : ℕ) : Set (ℕ → ℕ) :=
  {path | ∀ t ≤ n, path t = x t}

def IsStairPathLaw (a : ℕ → ℝ) (μ : Measure (ℕ → ℕ)) : Prop :=
  IsProbabilityMeasure μ ∧
    μ {path | path 0 = 0} = 1 ∧
    ∀ (n : ℕ) (x : ℕ → ℕ),
      μ (historyCylinder x (n + 1)) =
        μ (historyCylinder x n) * (stairKernel (a n) (x n)) {x (n + 1)}

def Claim : Prop :=
    ∃ (a : ℕ → ℝ) (μ : Measure (ℕ → ℕ)),
      (∀ t, 8 ≤ a t) ∧ Monotone a ∧ Tendsto a atTop atTop ∧
        IsStairPathLaw a μ ∧ (∀ᵐ path ∂μ, Tendsto path atTop atTop) 

end Src.S_arxiv_1808_10121


open Filter MeasureTheory ProbabilityTheory Set Finset Topology Preorder Function
open scoped ENNReal

namespace Src.S_arxiv_1808_10121

noncomputable section

lemma resampleSecond_nonneg (j l : ℕ) : 0 ≤ resampleSecond j l := by
  unfold resampleSecond
  positivity

lemma resampleSecond_le_one (j l : ℕ) : resampleSecond j l ≤ 1 := by
  unfold resampleSecond
  have h : (j:ℝ)^2 ≤ (j:ℝ)^2 + (l:ℝ)^2 := by nlinarith [sq_nonneg (l:ℝ)]
  by_cases hj : (j:ℝ)^2 + (l:ℝ)^2 = 0
  · simp [hj]
  · exact (div_le_one (lt_of_le_of_ne (by positivity) (Ne.symm hj))).mpr h

lemma upFraction_nonneg (k : ℕ) : 0 ≤ upFraction k := by
  unfold upFraction
  split
  · norm_num
  · exact resampleSecond_nonneg _ _

lemma upFraction_le_half (k : ℕ) : upFraction k ≤ 1/2 := by
  unfold upFraction
  split
  · norm_num
  · unfold resampleSecond
    have hle : ((k/2+1:ℕ):ℝ)^2 ≤ ((k/2+2:ℕ):ℝ)^2 := by
      apply sq_le_sq'
      · have : (0:ℝ) ≤ ((k/2+1:ℕ):ℝ) := by positivity
        have : (0:ℝ) ≤ ((k/2+2:ℕ):ℝ) := by positivity
        linarith
      · exact_mod_cast Nat.le_succ _
    have hpos : (0:ℝ) < ((k/2+1:ℕ):ℝ)^2 + ((k/2+2:ℕ):ℝ)^2 := by positivity
    rw [div_le_iff₀ hpos]
    linarith

lemma upFraction_ge_fifth (k : ℕ) : 1/5 ≤ upFraction k := by
  unfold upFraction
  split
  · norm_num
  · unfold resampleSecond
    have hj1 : (1:ℝ) ≤ ((k/2+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hcast : ((k/2+2:ℕ):ℝ) = ((k/2+1:ℕ):ℝ) + 1 := by
      have : k/2+2 = (k/2+1)+1 := rfl
      exact_mod_cast this
    rw [hcast]
    have hpos : (0:ℝ) < ((k/2+1:ℕ):ℝ)^2 + (((k/2+1:ℕ):ℝ)+1)^2 := by positivity
    rw [le_div_iff₀ hpos]
    nlinarith

lemma downFraction_nonneg (k : ℕ) : 0 ≤ downFraction k := by
  unfold downFraction
  split
  · exact le_refl _
  · split
    · exact resampleSecond_nonneg _ _
    · norm_num

lemma downFraction_le_one (k : ℕ) : downFraction k ≤ 1 := by
  unfold downFraction
  split
  · norm_num
  · split
    · exact resampleSecond_le_one _ _
    · norm_num

end

noncomputable section

def upProb (b : ℝ) (k : ℕ) : ℝ := (1/2 + 4/b) * upFraction k
def downProb (b : ℝ) (k : ℕ) : ℝ := (1/2 - 4/b) * downFraction k
def stayProb (b : ℝ) (k : ℕ) : ℝ := 1 - (upProb b k + downProb b k)

lemma factor_up_bounds (b : ℝ) (hb : 8 ≤ b) : 1/2 ≤ 1/2 + 4/b ∧ 1/2 + 4/b ≤ 1 := by
  have hbpos : 0 < b := by linarith
  have h4 : 0 < 4/b := by positivity
  have h4le : 4/b ≤ 1/2 := by
    rw [div_le_iff₀ hbpos]
    linarith
  constructor <;> linarith

lemma factor_down_bounds (b : ℝ) (hb : 8 ≤ b) : 0 ≤ 1/2 - 4/b ∧ 1/2 - 4/b ≤ 1/2 := by
  have hbpos : 0 < b := by linarith
  have h4 : 0 < 4/b := by positivity
  have h4le : 4/b ≤ 1/2 := by
    rw [div_le_iff₀ hbpos]
    linarith
  constructor <;> linarith

lemma upProb_nonneg (b : ℝ) (hb : 8 ≤ b) (k : ℕ) : 0 ≤ upProb b k := by
  unfold upProb
  have := factor_up_bounds b hb
  exact mul_nonneg (by linarith) (upFraction_nonneg k)

lemma upProb_ge_tenth (b : ℝ) (hb : 8 ≤ b) (k : ℕ) : 1/10 ≤ upProb b k := by
  unfold upProb
  have hf := factor_up_bounds b hb
  have := upFraction_ge_fifth k
  have hpos : 0 ≤ upFraction k := upFraction_nonneg k
  calc
    1/10 = (1/2:ℝ)*(1/5) := by norm_num
    _ ≤ (1/2 + 4/b) * upFraction k := by
      apply mul_le_mul hf.1 this (by norm_num) (by linarith)

lemma upProb_le_half (b : ℝ) (hb : 8 ≤ b) (k : ℕ) : upProb b k ≤ 1/2 := by
  unfold upProb
  have hf := factor_up_bounds b hb
  have := upFraction_le_half k
  have hpos := upFraction_nonneg k
  calc
    (1/2 + 4/b) * upFraction k ≤ 1 * (1/2) := by
      apply mul_le_mul hf.2 this hpos (by norm_num)
    _ = 1/2 := by norm_num

lemma downProb_nonneg (b : ℝ) (hb : 8 ≤ b) (k : ℕ) : 0 ≤ downProb b k := by
  unfold downProb
  have := factor_down_bounds b hb
  exact mul_nonneg this.1 (downFraction_nonneg k)

lemma downProb_le_half (b : ℝ) (hb : 8 ≤ b) (k : ℕ) : downProb b k ≤ 1/2 := by
  unfold downProb
  have hf := factor_down_bounds b hb
  have := downFraction_le_one k
  have hpos := downFraction_nonneg k
  calc
    (1/2 - 4/b) * downFraction k ≤ (1/2) * 1 := by
      apply mul_le_mul hf.2 this hpos (by norm_num)
    _ = 1/2 := by norm_num

lemma stayProb_nonneg (b : ℝ) (hb : 8 ≤ b) (k : ℕ) : 0 ≤ stayProb b k := by
  unfold stayProb
  have := upProb_le_half b hb k
  have := downProb_le_half b hb k
  linarith

lemma stairRow_eq (b : ℝ) (k : ℕ) :
    stairRow b k =
      ENNReal.ofReal (upProb b k) • Measure.dirac (k+1) +
      ENNReal.ofReal (downProb b k) • Measure.dirac (k-1) +
      ENNReal.ofReal (stayProb b k) • Measure.dirac k := by
  unfold stairRow
  simp only [upProb, downProb, stayProb]

lemma isProbabilityMeasure_stairRow (b : ℝ) (hb : 8 ≤ b) (k : ℕ) :
    IsProbabilityMeasure (stairRow b k) := by
  refine ⟨?_⟩
  rw [stairRow_eq]
  have hu := upProb_nonneg b hb k
  have hd := downProb_nonneg b hb k
  have hs := stayProb_nonneg b hb k
  simp only [Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
  rw [← ENNReal.ofReal_add hu hd, ← ENNReal.ofReal_add (add_nonneg hu hd) hs]
  have hone : upProb b k + downProb b k + stayProb b k = 1 := by
    unfold stayProb
    ring
  rw [hone, ENNReal.ofReal_one]

lemma integral_stairRow (b : ℝ) (hb : 8 ≤ b) (k : ℕ) (f : ℕ → ℝ) :
    ∫ y, f y ∂(stairRow b k) =
      upProb b k * f (k+1) + downProb b k * f (k-1) + stayProb b k * f k := by
  have hdir : ∀ a : ℕ, Integrable f (Measure.dirac a) := fun a ↦ integrable_dirac (by simp)
  have hu := upProb_nonneg b hb k
  have hdp := downProb_nonneg b hb k
  have hs := stayProb_nonneg b hb k
  have h1 : Integrable f (ENNReal.ofReal (upProb b k) • Measure.dirac (k+1)) :=
    (hdir (k+1)).smul_measure (by simp)
  have h2 : Integrable f (ENNReal.ofReal (downProb b k) • Measure.dirac (k-1)) :=
    (hdir (k-1)).smul_measure (by simp)
  have h3 : Integrable f (ENNReal.ofReal (stayProb b k) • Measure.dirac k) :=
    (hdir k).smul_measure (by simp)
  have h12 : Integrable f
      (ENNReal.ofReal (upProb b k) • Measure.dirac (k+1) +
        ENNReal.ofReal (downProb b k) • Measure.dirac (k-1)) :=
    integrable_add_measure.2 ⟨h1, h2⟩
  rw [stairRow_eq, integral_add_measure h12 h3, integral_add_measure h1 h2]
  simp only [integral_smul_measure, integral_dirac, smul_eq_mul,
    ENNReal.toReal_ofReal hu, ENNReal.toReal_ofReal hdp, ENNReal.toReal_ofReal hs]

end

noncomputable section

lemma resample_ge_half_sub_inv (j : ℝ) (hj : 1 ≤ j) :
    1/2 - 1/j ≤ j^2 / (j^2 + (j+1)^2) := by
  have hjpos : 0 < j := lt_of_lt_of_le zero_lt_one hj
  have hden : 0 < j^2 + (j+1)^2 := by positivity
  rw [le_div_iff₀ hden]
  have hje : j ≠ 0 := ne_of_gt hjpos
  field_simp [hje]
  nlinarith [sq_nonneg j, sq_nonneg (j+1)]

lemma resample_le_half_add_inv (j : ℝ) (hj : 1 ≤ j) :
    j^2 / (j^2 + (j-1)^2) ≤ 1/2 + 1/j := by
  have hjpos : 0 < j := lt_of_lt_of_le zero_lt_one hj
  have hden : 0 < j^2 + (j-1)^2 := by positivity
  rw [div_le_iff₀ hden]
  have hje : j ≠ 0 := ne_of_gt hjpos
  field_simp [hje]
  nlinarith [sq_nonneg j, sq_nonneg (j-1)]

lemma resample_ge_half (j : ℝ) (hj : 1 ≤ j) :
    1/2 ≤ j^2 / (j^2 + (j-1)^2) := by
  have hden : 0 < j^2 + (j-1)^2 := by positivity
  rw [le_div_iff₀ hden]
  nlinarith [sq_nonneg (j-1), sq_nonneg j]

lemma half_sub_inv_le_upFraction (k : ℕ) :
    1/2 - 1/((k/2+1:ℕ):ℝ) ≤ upFraction k := by
  unfold upFraction
  split
  · have : (0:ℝ) ≤ 1/((k/2+1:ℕ):ℝ) := by positivity
    linarith
  · unfold resampleSecond
    have hj : (1:ℝ) ≤ ((k/2+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hcast : ((k/2+2:ℕ):ℝ) = ((k/2+1:ℕ):ℝ) + 1 := by
      have : k/2+2 = (k/2+1)+1 := rfl
      exact_mod_cast this
    rw [hcast]
    exact resample_ge_half_sub_inv _ hj

lemma downFraction_le_half_add_inv (k : ℕ) (hk : 1 ≤ k) :
    downFraction k ≤ 1/2 + 1/((k/2+1:ℕ):ℝ) := by
  have hk0 : k ≠ 0 := by omega
  unfold downFraction
  rw [if_neg hk0]
  by_cases hkeven : k % 2 = 0
  · rw [if_pos hkeven]
    unfold resampleSecond
    have hj : (1:ℝ) ≤ ((k/2+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
    have hcast : ((k/2:ℕ):ℝ) = ((k/2+1:ℕ):ℝ) - 1 := by
      have := Nat.cast_add (R:=ℝ) (k/2) 1
      push_cast at this ⊢
      linarith
    rw [hcast]
    exact resample_le_half_add_inv _ hj
  · rw [if_neg hkeven]
    have : (0:ℝ) ≤ 1/((k/2+1:ℕ):ℝ) := by positivity
    linarith

lemma half_le_downFraction (k : ℕ) (hk : 1 ≤ k) (hkeven : k % 2 = 0) :
    1/2 ≤ downFraction k := by
  have hk0 : k ≠ 0 := by omega
  unfold downFraction
  rw [if_neg hk0, if_pos hkeven]
  unfold resampleSecond
  have hj : (1:ℝ) ≤ ((k/2+1:ℕ):ℝ) := by exact_mod_cast Nat.succ_le_succ (Nat.zero_le _)
  have hcast : ((k/2:ℕ):ℝ) = ((k/2+1:ℕ):ℝ) - 1 := by
    have := Nat.cast_add (R:=ℝ) (k/2) 1
    push_cast at this ⊢
    linarith
  rw [hcast]
  exact resample_ge_half _ hj

lemma downFraction_ge_half_sub_inv (k : ℕ) (hk : 1 ≤ k) :
    1/2 - 1/((k/2+1:ℕ):ℝ) ≤ downFraction k := by
  by_cases hkeven : k % 2 = 0
  · have := half_le_downFraction k hk hkeven
    have : (0:ℝ) ≤ 1/((k/2+1:ℕ):ℝ) := by positivity
    linarith
  · have hk0 : k ≠ 0 := by omega
    unfold downFraction
    rw [if_neg hk0, if_neg hkeven]
    have : (0:ℝ) ≤ 1/((k/2+1:ℕ):ℝ) := by positivity
    linarith

end

noncomputable section

lemma tendsto_half_add_inv_nat :
    Tendsto (fun k : ℕ => 1/((k/2+1:ℕ):ℝ)) atTop (𝓝 0) := by
  have hj : Tendsto (fun k : ℕ => k/2+1) atTop atTop := by
    apply tendsto_atTop_atTop.2
    intro b
    refine ⟨2*b, fun a ha => ?_⟩
    have hdiv : b ≤ a/2 := by
      rw [Nat.le_div_iff_mul_le zero_lt_two]
      simpa [mul_comm] using ha
    omega
  have hjc : Tendsto (fun k : ℕ => ((k/2+1:ℕ):ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hj
  have := tendsto_inv_atTop_zero.comp hjc
  simpa [Function.comp_def, one_div] using this

lemma tendsto_upFraction : Tendsto upFraction atTop (𝓝 (1/2:ℝ)) := by
  have hlow : Tendsto (fun k : ℕ => 1/2 - 1/((k/2+1:ℕ):ℝ)) atTop (𝓝 (1/2:ℝ)) := by
    simpa using tendsto_const_nhds.sub tendsto_half_add_inv_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow tendsto_const_nhds
    (Eventually.of_forall half_sub_inv_le_upFraction)
    (Eventually.of_forall upFraction_le_half)

lemma tendsto_downFraction : Tendsto downFraction atTop (𝓝 (1/2:ℝ)) := by
  have hlow : Tendsto (fun k : ℕ => 1/2 - 1/((k/2+1:ℕ):ℝ)) atTop (𝓝 (1/2:ℝ)) := by
    simpa using tendsto_const_nhds.sub tendsto_half_add_inv_nat
  have hhigh : Tendsto (fun k : ℕ => 1/2 + 1/((k/2+1:ℕ):ℝ)) atTop (𝓝 (1/2:ℝ)) := by
    simpa using tendsto_const_nhds.add tendsto_half_add_inv_nat
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlow hhigh
    (eventually_atTop.2 ⟨1, fun k hk => downFraction_ge_half_sub_inv k hk⟩)
    (eventually_atTop.2 ⟨1, fun k hk => downFraction_le_half_add_inv k hk⟩)

def drift (b : ℝ) (k : ℕ) : ℝ := upProb b k - downProb b k

lemma tendsto_drift (b : ℝ) : Tendsto (drift b) atTop (𝓝 (4/b)) := by
  unfold drift upProb downProb
  have hu := tendsto_upFraction.const_mul (1/2 + 4/b)
  have hd := tendsto_downFraction.const_mul (1/2 - 4/b)
  have := hu.sub hd
  convert this using 1
  ring_nf

lemma exists_drift_threshold (b : ℝ) (hb : 8 ≤ b) :
    ∃ L0 : ℕ, ∀ k ≥ L0, 2/b ≤ drift b k := by
  have hbpos : 0 < b := by linarith
  have hlt : 2/b < 4/b := by
    apply div_lt_div_of_pos_right _ hbpos
    norm_num
  have hev := (tendsto_drift b).eventually (eventually_gt_nhds hlt)
  rw [eventually_atTop] at hev
  obtain ⟨L0, hL0⟩ := hev
  exact ⟨L0, fun k hk => le_of_lt (hL0 k hk)⟩

end

noncomputable section

lemma exp_le_one_add_add_sq {x : ℝ} (hx : |x| ≤ 1) :
    Real.exp x ≤ 1 + x + x^2 := by
  have h := Real.norm_exp_sub_one_sub_id_le (x := x) (by simpa using hx)
  have h2 : Real.exp x - 1 - x ≤ |Real.exp x - 1 - x| := le_abs_self _
  have h3 : |Real.exp x - 1 - x| ≤ |x|^2 := by simpa using h
  have h4 : |x|^2 = x^2 := sq_abs x
  linarith

def V (lam : ℝ) (k : ℕ) : ℝ := Real.exp (-lam * k)

lemma V_pos (lam : ℝ) (k : ℕ) : 0 < V lam k := by
  unfold V
  positivity

lemma V_succ (lam : ℝ) (k : ℕ) : V lam (k+1) = V lam k * Real.exp (-lam) := by
  unfold V
  rw [← Real.exp_add]
  congr 1
  push_cast
  ring

lemma V_pred (lam : ℝ) (k : ℕ) (hk : 1 ≤ k) :
    V lam (k-1) = V lam k * Real.exp lam := by
  unfold V
  rw [← Real.exp_add]
  congr 1
  have hcast : ((k-1:ℕ):ℝ) = (k:ℝ) - 1 := by
    rw [Nat.cast_sub hk]
    simp
  rw [hcast]
  ring

lemma rowExpect_V_le (b : ℝ) (hb : 8 ≤ b) (L0 : ℕ)
    (hL0 : ∀ k ≥ L0, 2/b ≤ drift b k) (k : ℕ) (hk : L0 ≤ k) (hk1 : 1 ≤ k) :
    ∫ y, V (1/b) y ∂(stairRow b k) ≤ V (1/b) k := by
  have hbpos : 0 < b := by linarith
  have hlampos : 0 < 1/b := by positivity
  have hlamle : 1/b ≤ 1 := by
    rw [div_le_iff₀ hbpos]
    linarith
  have hlamabs : |1/b| ≤ 1 := by
    rw [abs_of_pos hlampos]
    exact hlamle
  have hnegabs : |-(1/b)| ≤ 1 := by
    rw [abs_neg]
    exact hlamabs
  have hexp_neg := exp_le_one_add_add_sq hnegabs
  have hexp_pos := exp_le_one_add_add_sq hlamabs
  have hu := upProb_nonneg b hb k
  have hd := downProb_nonneg b hb k
  have hs := stayProb_nonneg b hb k
  have hsum : upProb b k + downProb b k + stayProb b k = 1 := by
    unfold stayProb
    ring
  have hdrift : 2/b ≤ upProb b k - downProb b k := hL0 k hk
  have hbracket :
      upProb b k * Real.exp (-(1/b)) + downProb b k * Real.exp (1/b) + stayProb b k ≤ 1 := by
    have h1 : upProb b k * Real.exp (-(1/b)) ≤
        upProb b k * (1 + (-(1/b)) + (-(1/b))^2) :=
      mul_le_mul_of_nonneg_left hexp_neg hu
    have h2 : downProb b k * Real.exp (1/b) ≤
        downProb b k * (1 + (1/b) + (1/b)^2) :=
      mul_le_mul_of_nonneg_left hexp_pos hd
    have h3 : upProb b k + downProb b k ≤ 1 := by linarith
    have h4 : (0:ℝ) ≤ (1/b)^2 := sq_nonneg _
    have h5 : (1/b)*(2/b) ≤ (1/b)*(upProb b k - downProb b k) :=
      mul_le_mul_of_nonneg_left hdrift (le_of_lt hlampos)
    have h6 : (1/b)^2*(upProb b k + downProb b k) ≤ (1/b)^2*1 :=
      mul_le_mul_of_nonneg_left h3 h4
    calc
      upProb b k * Real.exp (-(1/b)) + downProb b k * Real.exp (1/b) + stayProb b k
          ≤ upProb b k * (1 + (-(1/b)) + (-(1/b))^2) +
              downProb b k * (1 + (1/b) + (1/b)^2) + stayProb b k := by
            exact add_le_add (add_le_add h1 h2) le_rfl
      _ = (upProb b k + downProb b k + stayProb b k) -
              (1/b)*(upProb b k - downProb b k) +
              (1/b)^2*(upProb b k + downProb b k) := by ring
      _ = 1 - (1/b)*(upProb b k - downProb b k) +
              (1/b)^2*(upProb b k + downProb b k) := by rw [hsum]
      _ ≤ 1 - (1/b)*(2/b) + (1/b)^2*1 := by linarith
      _ ≤ 1 := by
            have h7 : (1/b)*(2/b) = 2*(1/b)^2 := by ring
            nlinarith
  rw [integral_stairRow b hb k (V (1/b)), V_succ, V_pred _ _ hk1]
  have hVpos := V_pos (1/b) k
  have : upProb b k * (V (1/b) k * Real.exp (-(1/b))) +
      downProb b k * (V (1/b) k * Real.exp (1/b)) +
      stayProb b k * V (1/b) k =
      V (1/b) k * (upProb b k * Real.exp (-(1/b)) +
        downProb b k * Real.exp (1/b) + stayProb b k) := by ring
  rw [this]
  calc
    V (1/b) k * (upProb b k * Real.exp (-(1/b)) +
        downProb b k * Real.exp (1/b) + stayProb b k)
        ≤ V (1/b) k * 1 := by
          apply mul_le_mul_of_nonneg_left hbracket (le_of_lt hVpos)
    _ = V (1/b) k := mul_one _

end

noncomputable section

def FHEvent (s m : ℕ) (A B : ℕ → Bool) : Set (ℕ → ℕ) :=
  {path | (∃ t ∈ Finset.Icc s (s+m), A (path t) = true) ∨
    ((∀ t ∈ Finset.Icc s (s+m), A (path t) = false) ∧ B (path (s+m)) = true)}

lemma historyCylinder_eq_iInter (x : ℕ → ℕ) (n : ℕ) :
    historyCylinder x n = ⋂ i : Set.Iic n, {path | path i.1 = x i.1} := by
  ext path
  constructor
  · intro h
    apply Set.mem_iInter.2
    intro i
    exact h i.1 i.2
  · intro h t ht
    exact Set.mem_iInter.1 h ⟨t, ht⟩

lemma measurableSet_historyCylinder (x : ℕ → ℕ) (n : ℕ) :
    MeasurableSet (historyCylinder x n) := by
  rw [historyCylinder_eq_iInter]
  apply MeasurableSet.iInter
  intro i
  exact (measurableSet_singleton (x i.1)).preimage (measurable_pi_apply i.1)

def finiteRestrict (s m : ℕ) (path : ℕ → ℕ) : Π t : Finset.Icc s (s+m), ℕ :=
  fun t => path t.1

lemma measurable_finiteRestrict (s m : ℕ) : Measurable (finiteRestrict s m) := by
  exact measurable_pi_lambda _ (fun t => measurable_pi_apply t.1)

def HistEvent (s m : ℕ) (A B : ℕ → Bool) : Set (Π t : Finset.Icc s (s+m), ℕ) :=
  {h | (∃ t, A (h t) = true) ∨
    ((∀ t, A (h t) = false) ∧
      B (h ⟨s+m, Finset.mem_Icc.2 ⟨Nat.le_add_right s m, le_refl _⟩⟩) = true)}

lemma FHEvent_eq_preimage (s m : ℕ) (A B : ℕ → Bool) :
    FHEvent s m A B = finiteRestrict s m ⁻¹' HistEvent s m A B := by
  ext path
  constructor
  · rintro (⟨t, ht, htA⟩ | ⟨hno, hB⟩)
    · exact Or.inl ⟨⟨t, ht⟩, htA⟩
    · exact Or.inr ⟨fun t => hno t.1 t.2, hB⟩
  · rintro (⟨t, htA⟩ | ⟨hno, hB⟩)
    · exact Or.inl ⟨t.1, t.2, htA⟩
    · exact Or.inr ⟨fun t ht => hno ⟨t, ht⟩, hB⟩

lemma measurableSet_FHEvent (s m : ℕ) (A B : ℕ → Bool) :
    MeasurableSet (FHEvent s m A B) := by
  rw [FHEvent_eq_preimage]
  exact (measurable_finiteRestrict _ _) MeasurableSet.of_discrete

lemma iUnion_historyCylinder (s : ℕ) :
    ⋃ x : (Π i : Set.Iic s, ℕ), historyCylinder (fun t => if h : t ≤ s then x ⟨t, h⟩ else 0) s = univ := by
  ext path
  simp only [mem_iUnion, mem_univ, iff_true]
  refine ⟨fun t => if h : t ≤ s then path t else 0, ?_⟩
  intro t ht
  simp [ht]

lemma pairwise_disjoint_historyCylinder (s : ℕ) :
    Pairwise (Disjoint on (fun x : (Π i : Set.Iic s, ℕ) =>
      historyCylinder (fun t => if h : t ≤ s then x ⟨t, h⟩ else 0) s)) := by
  intro x y hxy
  apply Set.disjoint_left.2
  intro path hpx hpy
  apply hxy
  funext i
  have h1 := hpx i.1 i.2
  have h2 := hpy i.1 i.2
  have hx : (fun t => if h : t ≤ s then x ⟨t, h⟩ else 0) i.1 = x i := by
    exact dif_pos i.2
  have hy : (fun t => if h : t ≤ s then y ⟨t, h⟩ else 0) i.1 = y i := by
    exact dif_pos i.2
  rw [hx] at h1
  rw [hy] at h2
  exact h1.symm.trans h2

lemma measure_eq_tsum_cylinder {μ : Measure (ℕ → ℕ)} (s : ℕ) (E : Set (ℕ → ℕ))
    (hE : MeasurableSet E) :
    μ E = ∑' x : (Π i : Set.Iic s, ℕ),
      μ (historyCylinder (fun t => if h : t ≤ s then x ⟨t, h⟩ else 0) s ∩ E) := by
  have hdis := pairwise_disjoint_historyCylinder s
  have hmeas : ∀ x : (Π i : Set.Iic s, ℕ),
      MeasurableSet (historyCylinder (fun t => if h : t ≤ s then x ⟨t, h⟩ else 0) s ∩ E) :=
    fun x => (measurableSet_historyCylinder _ _).inter hE
  have hdis' : Pairwise (Disjoint on (fun x : (Π i : Set.Iic s, ℕ) =>
      historyCylinder (fun t => if h : t ≤ s then x ⟨t, h⟩ else 0) s ∩ E)) := by
    intro x y hxy
    exact (hdis hxy).mono inter_subset_left inter_subset_left
  have hunion : E = ⋃ x : (Π i : Set.Iic s, ℕ),
      historyCylinder (fun t => if h : t ≤ s then x ⟨t, h⟩ else 0) s ∩ E := by
    have := iUnion_historyCylinder s
    calc
      E = univ ∩ E := by simp
      _ = (⋃ x : (Π i : Set.Iic s, ℕ),
            historyCylinder (fun t => if h : t ≤ s then x ⟨t, h⟩ else 0) s) ∩ E := by rw [this]
      _ = ⋃ x : (Π i : Set.Iic s, ℕ),
            historyCylinder (fun t => if h : t ≤ s then x ⟨t, h⟩ else 0) s ∩ E := by
              rw [iUnion_inter]
  conv_lhs => rw [hunion]
  rw [measure_iUnion hdis' hmeas]

end

noncomputable section

lemma historyCylinder_eq_iUnion_update (x : ℕ → ℕ) (n : ℕ) :
    historyCylinder x n = ⋃ y : ℕ, historyCylinder (Function.update x (n+1) y) (n+1) := by
  ext path
  constructor
  · intro h
    apply Set.mem_iUnion.2
    refine ⟨path (n+1), ?_⟩
    intro t ht
    by_cases hts : t = n+1
    · subst hts
      simp
    · have htn : t ≤ n := Nat.le_of_lt_succ (lt_of_le_of_ne ht hts)
      rw [Function.update_of_ne hts]
      exact h t htn
  · intro h
    obtain ⟨y, hy⟩ := Set.mem_iUnion.1 h
    intro t ht
    have hts : t ≠ n+1 := ne_of_lt (Nat.lt_succ_of_le ht)
    have := hy t (le_trans ht (Nat.le_succ n))
    rwa [Function.update_of_ne hts] at this

lemma pairwise_disjoint_update (x : ℕ → ℕ) (n : ℕ) :
    Pairwise (Disjoint on (fun y : ℕ => historyCylinder (Function.update x (n+1) y) (n+1))) := by
  intro y y' hyy'
  apply Set.disjoint_left.2
  intro path hpy hpy'
  apply hyy'
  have h1 := hpy (n+1) (le_refl _)
  have h2 := hpy' (n+1) (le_refl _)
  rw [Function.update_self] at h1 h2
  exact h1.symm.trans h2

lemma measure_inter_cylinder_eq_tsum {μ : Measure (ℕ → ℕ)} (x : ℕ → ℕ) (n : ℕ)
    (E : Set (ℕ → ℕ)) (hE : MeasurableSet E) :
    μ (historyCylinder x n ∩ E) =
      ∑' y : ℕ, μ (historyCylinder (Function.update x (n+1) y) (n+1) ∩ E) := by
  have hdis := pairwise_disjoint_update x n
  have hdis' : Pairwise (Disjoint on (fun y : ℕ =>
      historyCylinder (Function.update x (n+1) y) (n+1) ∩ E)) := by
    intro y y' hyy'
    exact (hdis hyy').mono inter_subset_left inter_subset_left
  have hmeas : ∀ y : ℕ,
      MeasurableSet (historyCylinder (Function.update x (n+1) y) (n+1) ∩ E) :=
    fun y => (measurableSet_historyCylinder _ _).inter hE
  have hunion : historyCylinder x n ∩ E =
      ⋃ y : ℕ, historyCylinder (Function.update x (n+1) y) (n+1) ∩ E := by
    conv_lhs => rw [historyCylinder_eq_iUnion_update x n]
    rw [iUnion_inter]
  rw [hunion, measure_iUnion hdis' hmeas]

end

noncomputable section

def walkProb (b : ℝ) (A B : ℕ → Bool) : ℕ → ℕ → ℝ≥0∞
  | 0, k => if A k then 1 else if B k then 1 else 0
  | m+1, k => if A k then 1 else ∑' y, stairRow b k {y} * walkProb b A B m y

lemma walkProb_zero (b : ℝ) (A B : ℕ → Bool) (k : ℕ) :
    walkProb b A B 0 k = if A k then 1 else if B k then 1 else 0 := rfl

lemma walkProb_succ (b : ℝ) (A B : ℕ → Bool) (m k : ℕ) :
    walkProb b A B (m+1) k =
      if A k then 1 else ∑' y, stairRow b k {y} * walkProb b A B m y := rfl

lemma tsum_measure_singleton (μ : Measure ℕ) :
    ∑' n, μ {n} = μ univ := by
  rw [← Measure.sum_smul_dirac μ]
  rw [Measure.sum_apply _ MeasurableSet.univ]
  simp [Measure.smul_apply, smul_eq_mul]

lemma walkProb_le_one (b : ℝ) (hb : 8 ≤ b) (A B : ℕ → Bool) (m k : ℕ) :
    walkProb b A B m k ≤ 1 := by
  induction m generalizing k with
  | zero =>
      rw [walkProb_zero]
      split
      · norm_num
      · split
        · norm_num
        · norm_num
  | succ m ih =>
      haveI := isProbabilityMeasure_stairRow b hb k
      rw [walkProb_succ]
      split
      · norm_num
      · calc
          ∑' y, stairRow b k {y} * walkProb b A B m y
              ≤ ∑' y, stairRow b k {y} * 1 := by
                apply ENNReal.tsum_le_tsum
                intro y
                exact mul_le_mul_of_nonneg_left (ih y) (by positivity)
          _ = ∑' y, stairRow b k {y} := by simp
          _ = stairRow b k univ := tsum_measure_singleton _
          _ = 1 := measure_univ

lemma walkProb_ne_top (b : ℝ) (hb : 8 ≤ b) (A B : ℕ → Bool) (m k : ℕ) :
    walkProb b A B m k ≠ ∞ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (walkProb_le_one b hb A B m k)

lemma integrable_walkProb_toReal (b : ℝ) (hb : 8 ≤ b) (A B : ℕ → Bool) (m k : ℕ) :
    Integrable (fun y => (walkProb b A B m y).toReal) (stairRow b k) := by
  haveI := isProbabilityMeasure_stairRow b hb k
  have hmeas : AEStronglyMeasurable (fun y => (walkProb b A B m y).toReal) (stairRow b k) :=
    Measurable.of_discrete.aestronglyMeasurable
  apply Integrable.of_bound hmeas 1
  apply ae_of_all
  intro y
  rw [Real.norm_of_nonneg ENNReal.toReal_nonneg]
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num)
    (by simpa using walkProb_le_one b hb A B m y)

lemma walkProb_toReal_succ (b : ℝ) (hb : 8 ≤ b) (A B : ℕ → Bool) (m k : ℕ) :
    (walkProb b A B (m+1) k).toReal =
      if A k then 1 else ∫ y, (walkProb b A B m y).toReal ∂(stairRow b k) := by
  haveI := isProbabilityMeasure_stairRow b hb k
  split
  · rw [walkProb_succ, if_pos ‹A k = true›]
    simp
  · rw [walkProb_succ, if_neg ‹¬A k = true›]
    rw [ENNReal.tsum_toReal_eq (fun y =>
      ENNReal.mul_ne_top (measure_ne_top _ _) (walkProb_ne_top b hb A B m y))]
    rw [integral_countable (integrable_walkProb_toReal b hb A B m k)]
    apply tsum_congr
    intro y
    rw [ENNReal.toReal_mul]
    rfl

lemma walkProb_toReal_zero (b : ℝ) (A B : ℕ → Bool) (k : ℕ) :
    (walkProb b A B 0 k).toReal = if A k then 1 else if B k then 1 else 0 := by
  rw [walkProb_zero]
  split
  · simp
  · split
    · simp
    · simp

end

noncomputable section

lemma historyCylinder_update_of_le (x : ℕ → ℕ) (n s : ℕ) (y : ℕ) (hs : s ≤ n) :
    historyCylinder (Function.update x (n+1) y) s = historyCylinder x s := by
  ext path
  constructor
  · intro h t ht
    have := h t ht
    rwa [Function.update_of_ne (ne_of_lt (Nat.lt_succ_of_le (le_trans ht hs)))] at this
  · intro h t ht
    rw [Function.update_of_ne (ne_of_lt (Nat.lt_succ_of_le (le_trans ht hs)))]
    exact h t ht

lemma measure_inter_cylinder_FHEvent {a : ℕ → ℝ} {μ : Measure (ℕ → ℕ)}
    (hlaw : IsStairPathLaw a μ) {b : ℝ} (hb : 8 ≤ b) (A B : ℕ → Bool) :
    ∀ (m s : ℕ) (x : ℕ → ℕ), (∀ i < m, a (s+i) = b) →
      μ (historyCylinder x s ∩ FHEvent s m A B) =
        μ (historyCylinder x s) * walkProb b A B m (x s) := by
  intro m
  induction m with
  | zero =>
      intro s x hpar
      have hset : historyCylinder x s ∩ FHEvent s 0 A B =
          if A (x s) then historyCylinder x s else
            if B (x s) then historyCylinder x s else ∅ := by
        ext path
        by_cases hpx : path ∈ historyCylinder x s
        · have hs : path s = x s := hpx s (le_refl _)
          constructor
          · rintro ⟨-, hE⟩
            rcases hE with (⟨t, ht, htA⟩ | ⟨hno, hB⟩)
            · have hts : t = s := by
                have := Finset.mem_Icc.1 ht
                omega
              subst hts
              rw [hs] at htA
              simp [htA, hpx]
            · have hBs : B (path s) = true := by simpa using hB
              rw [hs] at hBs
              by_cases hA : A (x s) = true
              · simp [hA, hpx]
              · simp [hA, hBs, hpx]
          · intro h
            by_cases hA : A (x s) = true
            · exact ⟨hpx, Or.inl ⟨s, by simp, by simpa [hs] using hA⟩⟩
            · by_cases hB : B (x s) = true
              · exact ⟨hpx, Or.inr ⟨by
                    intro t ht
                    have hts : t = s := by
                      have := Finset.mem_Icc.1 ht
                      omega
                    subst hts
                    simpa [hs] using hA, by simpa [hs] using hB⟩⟩
              · simp [hA, hB] at h
        · constructor
          · rintro ⟨h, -⟩
            exact absurd h hpx
          · intro h
            split at h
            · exact absurd h hpx
            · split at h
              · exact absurd h hpx
              · simp at h
      rw [hset, walkProb_zero]
      split
      · simp
      · split
        · simp
        · simp
  | succ m ih =>
      intro s x hpar
      by_cases hA : A (x s) = true
      · have hset : historyCylinder x s ∩ FHEvent s (m+1) A B = historyCylinder x s := by
          ext path
          constructor
          · exact fun h => h.1
          · intro h
            exact ⟨h, Or.inl ⟨s, by simp, by simpa [h s (le_refl _)] using hA⟩⟩
        rw [hset, walkProb_succ, if_pos hA]
        simp
      · have hinter : historyCylinder x s ∩ FHEvent s (m+1) A B =
            historyCylinder x s ∩ FHEvent (s+1) m A B := by
          ext path
          constructor
          · rintro ⟨hpx, hE⟩
            refine ⟨hpx, ?_⟩
            rcases hE with (⟨t, ht, htA⟩ | ⟨hno, hB⟩)
            · have hts : t ≠ s := by
                intro hts
                apply hA
                have hs := hpx s (le_refl _)
                have htA' : A (path s) = true := by simpa [hts] using htA
                rw [hs] at htA'
                exact htA'
              have htI := Finset.mem_Icc.1 ht
              apply Or.inl
              refine ⟨t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, htA⟩
            · apply Or.inr
              refine ⟨fun u hu => hno u (Finset.mem_Icc.2 ⟨by
                have := Finset.mem_Icc.1 hu
                omega, by
                have := Finset.mem_Icc.1 hu
                omega⟩), ?_⟩
              have hend : s + (m+1) = (s+1) + m := by omega
              simpa [hend] using hB
          · rintro ⟨hpx, hE⟩
            refine ⟨hpx, ?_⟩
            rcases hE with (⟨t, ht, htA⟩ | ⟨hno, hB⟩)
            · have htI := Finset.mem_Icc.1 ht
              exact Or.inl ⟨t, Finset.mem_Icc.2 ⟨by omega, by omega⟩, htA⟩
            · apply Or.inr
              refine ⟨fun u hu => ?_, ?_⟩
              · by_cases hus : u = s
                · have hs := hpx s (le_refl _)
                  rw [hus, hs]
                  exact Bool.eq_false_iff.2 hA
                · exact hno u (Finset.mem_Icc.2 ⟨by
                    have := Finset.mem_Icc.1 hu
                    omega, by
                    have := Finset.mem_Icc.1 hu
                    omega⟩)
              · have hend : s + (m+1) = (s+1) + m := by omega
                simpa [hend] using hB
        rw [hinter]
        rw [measure_inter_cylinder_eq_tsum x s (FHEvent (s+1) m A B)
          (measurableSet_FHEvent _ _ _ _)]
        have hpar' : ∀ i < m, a ((s+1)+i) = b := by
          intro i hi
          have := hpar (i+1) (by omega)
          simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using this
        have hstep : ∀ y : ℕ,
            μ (historyCylinder (Function.update x (s+1) y) (s+1) ∩ FHEvent (s+1) m A B) =
              μ (historyCylinder (Function.update x (s+1) y) (s+1)) *
                walkProb b A B m ((Function.update x (s+1) y) (s+1)) :=
          fun y => ih (s+1) (Function.update x (s+1) y) hpar'
        have hcyl : ∀ y : ℕ,
            μ (historyCylinder (Function.update x (s+1) y) (s+1)) =
              μ (historyCylinder x s) * stairRow b (x s) {y} := by
          intro y
          have hrec := hlaw.2.2 s (Function.update x (s+1) y)
          have hcs : historyCylinder (Function.update x (s+1) y) s = historyCylinder x s :=
            historyCylinder_update_of_le x s s y (le_refl _)
          have hxs : Function.update x (s+1) y s = x s := by
            apply Function.update_of_ne
            omega
          have hy : Function.update x (s+1) y (s+1) = y := Function.update_self _ _ _
          have has : a s = b := hpar 0 (by omega)
          rw [hcs, hxs, hy, has] at hrec
          simpa [stairKernel] using hrec
        calc
          ∑' y : ℕ, μ (historyCylinder (Function.update x (s+1) y) (s+1) ∩ FHEvent (s+1) m A B)
              = ∑' y : ℕ, μ (historyCylinder (Function.update x (s+1) y) (s+1)) *
                  walkProb b A B m y := by
                apply tsum_congr
                intro y
                rw [hstep y, Function.update_self]
          _ = ∑' y : ℕ, (μ (historyCylinder x s) * stairRow b (x s) {y}) *
                  walkProb b A B m y := by
                apply tsum_congr
                intro y
                rw [hcyl y]
          _ = μ (historyCylinder x s) *
                ∑' y : ℕ, stairRow b (x s) {y} * walkProb b A B m y := by
                rw [← ENNReal.tsum_mul_left]
                apply tsum_congr
                intro y
                ring
          _ = μ (historyCylinder x s) * walkProb b A B (m+1) (x s) := by
                rw [walkProb_succ, if_neg hA]

end

noncomputable section

def histExt (s : ℕ) (x : Π i : Set.Iic s, ℕ) : ℕ → ℕ :=
  fun t => if h : t ≤ s then x ⟨t, h⟩ else 0

lemma histExt_apply_self (s : ℕ) (x : Π i : Set.Iic s, ℕ) :
    histExt s x s = x ⟨s, le_refl s⟩ := by
  unfold histExt
  exact dif_pos (le_refl _)

lemma measure_le_of_cylinder_bound {μ : Measure (ℕ → ℕ)} (hprob : IsProbabilityMeasure μ)
    (s : ℕ) (E : Set (ℕ → ℕ)) (hE : MeasurableSet E) (ε : ℝ≥0∞)
    (h : ∀ x : (Π i : Set.Iic s, ℕ),
      μ (historyCylinder (histExt s x) s ∩ E) ≤ μ (historyCylinder (histExt s x) s) * ε) :
    μ E ≤ ε := by
  have hsum : ∑' x : (Π i : Set.Iic s, ℕ), μ (historyCylinder (histExt s x) s) = 1 := by
    have h0 := measure_eq_tsum_cylinder (μ := μ) s univ MeasurableSet.univ
    simp only [inter_univ, measure_univ] at h0
    unfold histExt
    exact h0.symm
  rw [measure_eq_tsum_cylinder (μ := μ) s E hE]
  calc
    ∑' x : (Π i : Set.Iic s, ℕ), μ (historyCylinder (histExt s x) s ∩ E)
        ≤ ∑' x : (Π i : Set.Iic s, ℕ), μ (historyCylinder (histExt s x) s) * ε :=
          ENNReal.tsum_le_tsum h
    _ = (∑' x : (Π i : Set.Iic s, ℕ), μ (historyCylinder (histExt s x) s)) * ε :=
          ENNReal.tsum_mul_right
    _ = 1 * ε := by rw [hsum]
    _ = ε := one_mul _

end

noncomputable section

lemma measure_FHEvent_le {a : ℕ → ℝ} {μ : Measure (ℕ → ℕ)}
    (hlaw : IsStairPathLaw a μ) {b : ℝ} (hb : 8 ≤ b) (A B : ℕ → Bool)
    (s m : ℕ) (hpar : ∀ i < m, a (s+i) = b) (ε : ℝ≥0∞)
    (hbound : ∀ k, walkProb b A B m k ≤ ε) :
    μ (FHEvent s m A B) ≤ ε := by
  apply measure_le_of_cylinder_bound hlaw.1 s (FHEvent s m A B)
    (measurableSet_FHEvent _ _ _ _) ε
  intro x
  have hfact := measure_inter_cylinder_FHEvent hlaw hb A B m s (histExt s x) hpar
  have hkle := hbound (histExt s x s)
  calc
    μ (historyCylinder (histExt s x) s ∩ FHEvent s m A B)
        = μ (historyCylinder (histExt s x) s) * walkProb b A B m (histExt s x s) := hfact
    _ ≤ μ (historyCylinder (histExt s x) s) * ε :=
          mul_le_mul_of_nonneg_left hkle (by positivity)

end

noncomputable section

def lowA (L : ℕ) (k : ℕ) : Bool := decide (k ≤ L)
def falseB (_ : ℕ) : Bool := false

lemma walkProb_toReal_nonneg (b : ℝ) (A B : ℕ → Bool) (m k : ℕ) :
    0 ≤ (walkProb b A B m k).toReal :=
  ENNReal.toReal_nonneg

lemma walkProb_toReal_le_one (b : ℝ) (hb : 8 ≤ b) (A B : ℕ → Bool) (m k : ℕ) :
    (walkProb b A B m k).toReal ≤ 1 := by
  have := walkProb_le_one b hb A B m k
  exact ENNReal.toReal_le_of_le_ofReal (by norm_num) (by simpa using this)

lemma walkProb_toReal_eq_one_of_A (b : ℝ) (A B : ℕ → Bool) (m k : ℕ) (hA : A k = true) :
    (walkProb b A B m k).toReal = 1 := by
  cases m with
  | zero =>
      rw [walkProb_zero, if_pos hA]
      simp
  | succ m =>
      rw [walkProb_succ, if_pos hA]
      simp

lemma lowProb_toReal_le (b : ℝ) (hb : 8 ≤ b) (L0 L' : ℕ)
    (hL0 : ∀ k ≥ L0, 2/b ≤ drift b k) (hL' : L0 ≤ L') :
    ∀ (m k : ℕ), L' < k →
      (walkProb b (lowA L') falseB m k).toReal ≤ V (1/b) k / V (1/b) L' := by
  intro m
  induction m with
  | zero =>
      intro k hk
      rw [walkProb_toReal_zero]
      have hA : ¬ lowA L' k = true := by
        simp [lowA, hk]
      rw [if_neg hA]
      simp [falseB]
      exact div_nonneg (le_of_lt (V_pos _ _)) (le_of_lt (V_pos _ _))
  | succ m ih =>
      intro k hk
      have hk1 : 1 ≤ k := by omega
      have hkL0 : L0 ≤ k := le_trans hL' (le_of_lt hk)
      have hA : ¬ lowA L' k = true := by
        simp [lowA, hk]
      rw [walkProb_toReal_succ b hb _ _ m k, if_neg hA]
      have hGint : Integrable (fun y =>
          if y ≤ L' then (1:ℝ) else V (1/b) y / V (1/b) L') (stairRow b k) := by
        haveI := isProbabilityMeasure_stairRow b hb k
        have hmeas : AEStronglyMeasurable (fun y =>
            if y ≤ L' then (1:ℝ) else V (1/b) y / V (1/b) L') (stairRow b k) :=
          Measurable.of_discrete.aestronglyMeasurable
        apply Integrable.of_bound hmeas (1 / V (1/b) L')
        apply ae_of_all
        intro y
        have hVpos := V_pos (1/b) L'
        have hVle : V (1/b) y ≤ 1 := by
          unfold V
          apply Real.exp_le_one_iff.2
          have : (0:ℝ) ≤ (1/b) * y := by positivity
          linarith
        have hratio : V (1/b) y / V (1/b) L' ≤ 1 / V (1/b) L' := by
          apply div_le_div_of_nonneg_right hVle (le_of_lt hVpos)
        have h1le : (1:ℝ) ≤ 1 / V (1/b) L' := by
          have hVL'le : V (1/b) L' ≤ 1 := by
            unfold V
            apply Real.exp_le_one_iff.2
            have : (0:ℝ) ≤ (1/b) * L' := by positivity
            linarith
          rw [le_div_iff₀ hVpos]
          linarith
        split
        · rw [Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1)]
          exact h1le
        · rw [Real.norm_of_nonneg (div_nonneg (le_of_lt (V_pos _ _)) (le_of_lt hVpos))]
          exact hratio
      have hmono : ∫ y, (walkProb b (lowA L') falseB m y).toReal ∂(stairRow b k) ≤
          ∫ y, (if y ≤ L' then (1:ℝ) else V (1/b) y / V (1/b) L') ∂(stairRow b k) := by
        apply integral_mono_ae (integrable_walkProb_toReal b hb _ _ m k) hGint
        apply ae_of_all
        intro y
        dsimp
        by_cases hy : y ≤ L'
        · rw [if_pos hy]
          have hAy : lowA L' y = true := by simp [lowA, hy]
          rw [walkProb_toReal_eq_one_of_A b _ _ m y hAy]
        · rw [if_neg hy]
          exact ih y (lt_of_not_ge hy)
      have hGval : ∫ y, (if y ≤ L' then (1:ℝ) else V (1/b) y / V (1/b) L') ∂(stairRow b k) =
          (∫ y, V (1/b) y ∂(stairRow b k)) / V (1/b) L' := by
        have hG : ∀ y ∈ ({k+1, k-1, k} : Set ℕ),
            (if y ≤ L' then (1:ℝ) else V (1/b) y / V (1/b) L') = V (1/b) y / V (1/b) L' := by
          intro y hy
          by_cases hyL : y ≤ L'
          · have : y = L' := by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
              rcases hy with rfl | rfl | rfl
              · omega
              · omega
              · omega
            rw [if_pos hyL, this]
            exact (div_self (ne_of_gt (V_pos _ _))).symm
          · rw [if_neg hyL]
        rw [integral_stairRow b hb k (fun y =>
            if y ≤ L' then (1:ℝ) else V (1/b) y / V (1/b) L')]
        rw [hG (k+1) (by simp), hG (k-1) (by simp), hG k (by simp)]
        rw [integral_stairRow b hb k (V (1/b))]
        ring
      have hV := rowExpect_V_le b hb L0 hL0 k hkL0 hk1
      have hVpos := V_pos (1/b) L'
      calc
        ∫ y, (walkProb b (lowA L') falseB m y).toReal ∂(stairRow b k)
            ≤ ∫ y, (if y ≤ L' then (1:ℝ) else V (1/b) y / V (1/b) L') ∂(stairRow b k) := hmono
        _ = (∫ y, V (1/b) y ∂(stairRow b k)) / V (1/b) L' := hGval
        _ ≤ V (1/b) k / V (1/b) L' := by
            exact div_le_div_of_nonneg_right hV (le_of_lt hVpos)

end

noncomputable section

def highA (H : ℕ) (k : ℕ) : Bool := decide (H ≤ k)

lemma integral_stairRow_ge_up (b : ℝ) (hb : 8 ≤ b) (k : ℕ) (f : ℕ → ℝ)
    (hf : ∀ y, 0 ≤ f y) :
    upProb b k * f (k+1) ≤ ∫ y, f y ∂(stairRow b k) := by
  rw [integral_stairRow b hb k f]
  have hd := downProb_nonneg b hb k
  have hs := stayProb_nonneg b hb k
  have h1 : 0 ≤ downProb b k * f (k-1) := mul_nonneg hd (hf _)
  have h2 : 0 ≤ stayProb b k * f k := mul_nonneg hs (hf _)
  linarith

lemma hitProb_ge_pow_mul (b : ℝ) (hb : 8 ≤ b) (H : ℕ) :
    ∀ (n m k : ℕ),
      (1/10:ℝ)^n * (walkProb b (highA H) falseB m (k+n)).toReal ≤
        (walkProb b (highA H) falseB (n+m) k).toReal := by
  intro n
  induction n with
  | zero =>
      intro m k
      simp
  | succ n ih =>
      intro m k
      by_cases hA : highA H k = true
      · have hsucc : (walkProb b (highA H) falseB (n+1+m) k).toReal = 1 :=
          walkProb_toReal_eq_one_of_A b _ _ _ k hA
        rw [hsucc]
        have hpow : (1/10:ℝ)^(n+1) ≤ 1 :=
          pow_le_one₀ (by norm_num) (by norm_num)
        have hFle := walkProb_toReal_le_one b hb (highA H) falseB m (k+(n+1))
        have hFnon := walkProb_toReal_nonneg b (highA H) falseB m (k+(n+1))
        have hpowF : (1/10:ℝ)^(n+1) * (walkProb b (highA H) falseB m (k+(n+1))).toReal ≤ 1 := by
          calc
            (1/10:ℝ)^(n+1) * (walkProb b (highA H) falseB m (k+(n+1))).toReal
                ≤ 1 * 1 := by
                  exact mul_le_mul hpow hFle hFnon (by norm_num)
            _ = 1 := one_mul _
        have harg : k + (n+1) = k + n + 1 := by omega
        simpa [harg] using hpowF
      · have hsucc : (walkProb b (highA H) falseB (n+1+m) k).toReal =
            ∫ y, (walkProb b (highA H) falseB (n+m) y).toReal ∂(stairRow b k) := by
          have harg : n+1+m = (n+m)+1 := by omega
          rw [harg, walkProb_toReal_succ b hb _ _ (n+m) k, if_neg hA]
        rw [hsucc]
        have hlow := integral_stairRow_ge_up b hb k
          (fun y => (walkProb b (highA H) falseB (n+m) y).toReal)
          (fun y => walkProb_toReal_nonneg b _ _ _ y)
        have hup := upProb_ge_tenth b hb k
        have hFnon := walkProb_toReal_nonneg b (highA H) falseB (n+m) (k+1)
        have hih := ih m (k+1)
        have harg : k+1+n = k+(n+1) := by omega
        calc
          (1/10:ℝ)^(n+1) * (walkProb b (highA H) falseB m (k+(n+1))).toReal
              = (1/10) * ((1/10:ℝ)^n *
                  (walkProb b (highA H) falseB m (k+1+n)).toReal) := by
                rw [harg]
                ring
          _ ≤ (1/10) * (walkProb b (highA H) falseB (n+m) (k+1)).toReal := by
                exact mul_le_mul_of_nonneg_left hih (by norm_num)
          _ ≤ upProb b k * (walkProb b (highA H) falseB (n+m) (k+1)).toReal := by
                exact mul_le_mul_of_nonneg_right hup hFnon
          _ ≤ ∫ y, (walkProb b (highA H) falseB (n+m) y).toReal ∂(stairRow b k) := hlow

lemma hitProb_ge_pow (b : ℝ) (hb : 8 ≤ b) (H k : ℕ) (hk : k < H) :
    (1/10:ℝ)^H ≤ (walkProb b (highA H) falseB H k).toReal := by
  have h := hitProb_ge_pow_mul b hb H H 0 k
  have hA : highA H (k+H) = true := by simp [highA, Nat.le_add_left]
  have hF : (walkProb b (highA H) falseB 0 (k+H)).toReal = 1 :=
    walkProb_toReal_eq_one_of_A b _ _ _ _ hA
  simpa [hF] using h

end

noncomputable section

lemma hitProb_add_ge (b : ℝ) (hb : 8 ≤ b) (H N : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : ∀ y < H, p ≤ (walkProb b (highA H) falseB N y).toReal) :
    ∀ (m k : ℕ),
      p + (1-p) * (walkProb b (highA H) falseB m k).toReal ≤
        (walkProb b (highA H) falseB (m+N) k).toReal := by
  intro m
  induction m with
  | zero =>
      intro k
      by_cases hA : highA H k = true
      · have hF0 : (walkProb b (highA H) falseB 0 k).toReal = 1 :=
          walkProb_toReal_eq_one_of_A b _ _ _ k hA
        have hFN : (walkProb b (highA H) falseB (0+N) k).toReal = 1 :=
          walkProb_toReal_eq_one_of_A b _ _ _ k hA
        rw [hF0, hFN]
        linarith
      · have hk : k < H := by simpa [highA] using hA
        have hF0 : (walkProb b (highA H) falseB 0 k).toReal = 0 := by
          rw [walkProb_toReal_zero, if_neg hA]
          simp [falseB]
        rw [hF0]
        simp only [zero_add, mul_zero, add_zero]
        exact hp k hk
  | succ m ih =>
      intro k
      by_cases hA : highA H k = true
      · have hF1 : (walkProb b (highA H) falseB (m+1) k).toReal = 1 :=
          walkProb_toReal_eq_one_of_A b _ _ _ k hA
        have hF2 : (walkProb b (highA H) falseB (m+1+N) k).toReal = 1 :=
          walkProb_toReal_eq_one_of_A b _ _ _ k hA
        rw [hF1, hF2]
        linarith
      · have harg : m+1+N = (m+N)+1 := by omega
        have hF1 : (walkProb b (highA H) falseB (m+1) k).toReal =
            ∫ y, (walkProb b (highA H) falseB m y).toReal ∂(stairRow b k) := by
          rw [walkProb_toReal_succ b hb _ _ m k, if_neg hA]
        have hF2 : (walkProb b (highA H) falseB (m+1+N) k).toReal =
            ∫ y, (walkProb b (highA H) falseB (m+N) y).toReal ∂(stairRow b k) := by
          rw [harg, walkProb_toReal_succ b hb _ _ (m+N) k, if_neg hA]
        haveI := isProbabilityMeasure_stairRow b hb k
        have hInt : Integrable (fun y => p + (1-p) *
            (walkProb b (highA H) falseB m y).toReal) (stairRow b k) := by
          apply Integrable.add (integrable_const p)
          exact (integrable_walkProb_toReal b hb _ _ m k).const_mul (1-p)
        have hInt2 : Integrable (fun y => (walkProb b (highA H) falseB (m+N) y).toReal)
            (stairRow b k) := integrable_walkProb_toReal b hb _ _ _ k
        have hmono : ∫ y, (p + (1-p) * (walkProb b (highA H) falseB m y).toReal) ∂(stairRow b k) ≤
            ∫ y, (walkProb b (highA H) falseB (m+N) y).toReal ∂(stairRow b k) := by
          apply integral_mono_ae hInt hInt2
          exact ae_of_all _ (fun y => ih y)
        have hlin : ∫ y, (p + (1-p) * (walkProb b (highA H) falseB m y).toReal) ∂(stairRow b k) =
            p + (1-p) * ∫ y, (walkProb b (highA H) falseB m y).toReal ∂(stairRow b k) := by
          rw [integral_add (integrable_const p)
            ((integrable_walkProb_toReal b hb _ _ m k).const_mul (1-p))]
          rw [integral_const, integral_const_mul]
          simp [Measure.real, measure_univ]
        rw [hF1, hF2]
        calc
          p + (1-p) * ∫ y, (walkProb b (highA H) falseB m y).toReal ∂(stairRow b k)
              = ∫ y, (p + (1-p) * (walkProb b (highA H) falseB m y).toReal) ∂(stairRow b k) :=
                hlin.symm
          _ ≤ ∫ y, (walkProb b (highA H) falseB (m+N) y).toReal ∂(stairRow b k) := hmono

lemma hitProb_mul_ge (b : ℝ) (hb : 8 ≤ b) (H N : ℕ) (p : ℝ)
    (hp0 : 0 ≤ p) (hp1 : p ≤ 1)
    (hp : ∀ y < H, p ≤ (walkProb b (highA H) falseB N y).toReal) :
    ∀ (M k : ℕ),
      1 - (1-p)^M ≤ (walkProb b (highA H) falseB (M*N) k).toReal := by
  intro M
  induction M with
  | zero =>
      intro k
      simp [walkProb_toReal_nonneg]
  | succ M ih =>
      intro k
      have harg : (M+1)*N = M*N + N := by ring
      rw [harg]
      have hadd := hitProb_add_ge b hb H N p hp0 hp1 hp (M*N) k
      have hM := ih k
      have hpow : 0 ≤ (1-p)^M := pow_nonneg (by linarith) _
      calc
        1 - (1-p)^(M+1) = p + (1-p) * (1 - (1-p)^M) := by ring
        _ ≤ p + (1-p) * (walkProb b (highA H) falseB (M*N) k).toReal := by
            have hp1' : 0 ≤ 1-p := by linarith
            have := mul_le_mul_of_nonneg_left hM hp1'
            linarith
        _ ≤ (walkProb b (highA H) falseB (M*N+N) k).toReal := hadd

end

noncomputable section

def falseA (_ : ℕ) : Bool := false
def lowB (H : ℕ) (k : ℕ) : Bool := decide (k < H)

lemma integral_walkProb_toReal_le_one (b : ℝ) (hb : 8 ≤ b) (A B : ℕ → Bool) (m k : ℕ) :
    ∫ y, (walkProb b A B m y).toReal ∂(stairRow b k) ≤ 1 := by
  haveI := isProbabilityMeasure_stairRow b hb k
  have hconst : Integrable (fun _ : ℕ => (1:ℝ)) (stairRow b k) := integrable_const _
  have hmono := integral_mono_ae (integrable_walkProb_toReal b hb A B m k) hconst
    (ae_of_all _ (fun y => walkProb_toReal_le_one b hb A B m y))
  simpa using hmono

lemma endLow_toReal_le_lowProb (b : ℝ) (hb : 8 ≤ b) (H L' : ℕ)
    (hHL : ∀ k, k < H → k ≤ L') :
    ∀ (m k : ℕ),
      (walkProb b falseA (lowB H) m k).toReal ≤
        (walkProb b (lowA L') falseB m k).toReal := by
  intro m
  induction m with
  | zero =>
      intro k
      rw [walkProb_toReal_zero, walkProb_toReal_zero]
      by_cases hkH : k < H
      · have hkL : k ≤ L' := hHL k hkH
        have hA : lowA L' k = true := by simp [lowA, hkL]
        have hB : lowB H k = true := by simp [lowB, hkH]
        rw [if_pos hA]
        simp [falseA, hB]
      · have hB : lowB H k = false := by simp [lowB, hkH]
        simp only [falseA, Bool.false_eq_true, if_false, hB]
        by_cases hkL : k ≤ L'
        · have hA : lowA L' k = true := by simp [lowA, hkL]
          rw [if_pos hA]
          norm_num
        · have hA : lowA L' k = false := by simp [lowA, hkL]
          rw [if_neg (by simp [hA])]
          simp [falseB]
  | succ m ih =>
      intro k
      have hAend : falseA k = false := rfl
      have hend : (walkProb b falseA (lowB H) (m+1) k).toReal =
          ∫ y, (walkProb b falseA (lowB H) m y).toReal ∂(stairRow b k) := by
        rw [walkProb_toReal_succ b hb _ _ m k]
        simp [falseA]
      by_cases hkL : k ≤ L'
      · have hA : lowA L' k = true := by simp [lowA, hkL]
        have hlow : (walkProb b (lowA L') falseB (m+1) k).toReal = 1 :=
          walkProb_toReal_eq_one_of_A b _ _ _ k hA
        rw [hend, hlow]
        exact integral_walkProb_toReal_le_one b hb _ _ m k
      · have hA : ¬ lowA L' k = true := by simp [lowA, hkL]
        have hlow : (walkProb b (lowA L') falseB (m+1) k).toReal =
            ∫ y, (walkProb b (lowA L') falseB m y).toReal ∂(stairRow b k) := by
          rw [walkProb_toReal_succ b hb _ _ m k, if_neg hA]
        rw [hend, hlow]
        apply integral_mono_ae (integrable_walkProb_toReal b hb _ _ m k)
          (integrable_walkProb_toReal b hb _ _ m k)
        exact ae_of_all _ (fun y => ih y)

lemma V_antitone (lam : ℝ) (hlam : 0 ≤ lam) {k l : ℕ} (hkl : k ≤ l) :
    V lam l ≤ V lam k := by
  unfold V
  apply Real.exp_le_exp.2
  have : lam * (k:ℝ) ≤ lam * (l:ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hlam
    exact_mod_cast hkl
  linarith

lemma endLow_toReal_le_delta_of_high (b : ℝ) (hb : 8 ≤ b) (L0 L' H H' : ℕ)
    (hL0 : ∀ k ≥ L0, 2/b ≤ drift b k) (hL' : L0 ≤ L')
    (hHL : ∀ k, k < H → k ≤ L') (hH'L : L' < H') :
    ∀ (m k : ℕ), H' ≤ k →
      (walkProb b falseA (lowB H) m k).toReal ≤ V (1/b) H' / V (1/b) L' := by
  intro m k hk
  have hlow := lowProb_toReal_le b hb L0 L' hL0 hL' m k (lt_of_lt_of_le hH'L hk)
  have hend := endLow_toReal_le_lowProb b hb H L' hHL m k
  have hV := V_antitone (1/b) (by positivity) hk
  have hVpos := V_pos (1/b) L'
  have hratio : V (1/b) k / V (1/b) L' ≤ V (1/b) H' / V (1/b) L' :=
    div_le_div_of_nonneg_right hV (le_of_lt hVpos)
  exact le_trans hend (le_trans hlow hratio)

lemma endLow_le_of_high (b : ℝ) (hb : 8 ≤ b) (L0 L' H H' : ℕ)
    (hL0 : ∀ k ≥ L0, 2/b ≤ drift b k) (hL' : L0 ≤ L')
    (hHL : ∀ k, k < H → k ≤ L') (hH'L : L' < H') :
    ∀ (T1 m k : ℕ),
      (walkProb b falseA (lowB H) (T1+m) k).toReal ≤
        (1 - (walkProb b (highA H') falseB T1 k).toReal) + V (1/b) H' / V (1/b) L' := by
  intro T1
  induction T1 with
  | zero =>
      intro m k
      by_cases hk : H' ≤ k
      · have hA : highA H' k = true := by simp [highA, hk]
        have hhit : (walkProb b (highA H') falseB 0 k).toReal = 1 :=
          walkProb_toReal_eq_one_of_A b _ _ _ k hA
        have hdelta := endLow_toReal_le_delta_of_high b hb L0 L' H H' hL0 hL' hHL hH'L m k hk
        simp only [zero_add]
        rw [hhit]
        simpa using hdelta
      · have hA : highA H' k = false := by simp [highA, hk]
        have hhit : (walkProb b (highA H') falseB 0 k).toReal = 0 := by
          rw [walkProb_toReal_zero]
          simp [hA, falseB]
        have hend := walkProb_toReal_le_one b hb falseA (lowB H) (0+m) k
        simp only [zero_add] at hend ⊢
        have hVpos := V_pos (1/b) H'
        have hV'pos := V_pos (1/b) L'
        have hdelta : 0 ≤ V (1/b) H' / V (1/b) L' :=
          div_nonneg (le_of_lt hVpos) (le_of_lt hV'pos)
        rw [hhit]
        linarith
  | succ T1 ih =>
      intro m k
      by_cases hk : H' ≤ k
      · have hA : highA H' k = true := by simp [highA, hk]
        have hhit : (walkProb b (highA H') falseB (T1+1) k).toReal = 1 :=
          walkProb_toReal_eq_one_of_A b _ _ _ k hA
        have hdelta := endLow_toReal_le_delta_of_high b hb L0 L' H H' hL0 hL' hHL hH'L
          (T1+1+m) k hk
        rw [hhit]
        simpa using hdelta
      · have hA : ¬ highA H' k = true := by simp [highA, hk]
        have harg : T1+1+m = (T1+m)+1 := by omega
        have hend : (walkProb b falseA (lowB H) (T1+1+m) k).toReal =
            ∫ y, (walkProb b falseA (lowB H) (T1+m) y).toReal ∂(stairRow b k) := by
          rw [harg, walkProb_toReal_succ b hb _ _ (T1+m) k]
          simp [falseA]
        have hhit : (walkProb b (highA H') falseB (T1+1) k).toReal =
            ∫ y, (walkProb b (highA H') falseB T1 y).toReal ∂(stairRow b k) := by
          rw [walkProb_toReal_succ b hb _ _ T1 k, if_neg hA]
        haveI := isProbabilityMeasure_stairRow b hb k
        have hInt : Integrable (fun y =>
            (1 - (walkProb b (highA H') falseB T1 y).toReal) + V (1/b) H' / V (1/b) L')
            (stairRow b k) := by
          apply Integrable.add _ (integrable_const _)
          exact (integrable_const _).sub (integrable_walkProb_toReal b hb _ _ T1 k)
        have hmono : ∫ y, (walkProb b falseA (lowB H) (T1+m) y).toReal ∂(stairRow b k) ≤
            ∫ y, ((1 - (walkProb b (highA H') falseB T1 y).toReal) + V (1/b) H' / V (1/b) L')
              ∂(stairRow b k) := by
          apply integral_mono_ae (integrable_walkProb_toReal b hb _ _ _ k) hInt
          exact ae_of_all _ (fun y => ih m y)
        have hlin : ∫ y, ((1 - (walkProb b (highA H') falseB T1 y).toReal) +
              V (1/b) H' / V (1/b) L') ∂(stairRow b k) =
            (1 - ∫ y, (walkProb b (highA H') falseB T1 y).toReal ∂(stairRow b k)) +
              V (1/b) H' / V (1/b) L' := by
          rw [integral_add (f := fun y => 1 - (walkProb b (highA H') falseB T1 y).toReal)
              (g := fun _ => V (1/b) H' / V (1/b) L')
              ((integrable_const _).sub (integrable_walkProb_toReal b hb _ _ T1 k))
              (integrable_const _)]
          rw [integral_sub (f := fun _ => (1:ℝ))
              (g := fun y => (walkProb b (highA H') falseB T1 y).toReal)
              (integrable_const _) (integrable_walkProb_toReal b hb _ _ T1 k)]
          rw [integral_const, integral_const]
          simp [Measure.real, measure_univ]
        rw [hend, hhit]
        calc
          ∫ y, (walkProb b falseA (lowB H) (T1+m) y).toReal ∂(stairRow b k)
              ≤ ∫ y, ((1 - (walkProb b (highA H') falseB T1 y).toReal) +
                  V (1/b) H' / V (1/b) L') ∂(stairRow b k) := hmono
          _ = (1 - ∫ y, (walkProb b (highA H') falseB T1 y).toReal ∂(stairRow b k)) +
                  V (1/b) H' / V (1/b) L' := hlin

end

noncomputable section

lemma tendsto_V (b : ℝ) (hb : 8 ≤ b) :
    Tendsto (fun k : ℕ => V (1/b) k) atTop (𝓝 0) := by
  have hbpos : 0 < b := by linarith
  have hneg : -(1/b) < 0 := by
    have : 0 < 1/b := by positivity
    linarith
  have hlin : Tendsto (fun k : ℕ => (-(1/b)) * (k:ℝ)) atTop atBot :=
    Filter.Tendsto.neg_mul_atTop hneg tendsto_const_nhds tendsto_natCast_atTop_atTop
  exact Real.tendsto_exp_atBot.comp hlin

lemma reach_exists (b : ℝ) (hb : 8 ≤ b) (L0 : ℕ)
    (hL0 : ∀ k ≥ L0, 2/b ≤ drift b k) (H : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ T ≥ 1, ∀ k,
      (walkProb b falseA (lowB H) T k).toReal ≤ ε := by
  let L' := max (H-1) L0
  have hL' : L0 ≤ L' := le_max_right _ _
  have hHL : ∀ k, k < H → k ≤ L' := by
    intro k hk
    have : k ≤ H-1 := by omega
    exact le_trans this (le_max_left _ _)
  have hVposL : 0 < V (1/b) L' := V_pos _ _
  have hhalf : 0 < (ε/2) * V (1/b) L' := mul_pos (by linarith) hVposL
  have hev := (tendsto_V b hb).eventually (eventually_lt_nhds hhalf)
  rw [eventually_atTop] at hev
  obtain ⟨H0, hH0⟩ := hev
  let H' := max H0 (L'+1)
  have hH'L : L' < H' := lt_of_lt_of_le (Nat.lt_succ_self L') (le_max_right _ _)
  have hdelta : V (1/b) H' / V (1/b) L' ≤ ε/2 := by
    have hVH' : V (1/b) H' < (ε/2) * V (1/b) L' := hH0 H' (le_max_left _ _)
    have : V (1/b) H' / V (1/b) L' < ε/2 := by
      rw [div_lt_iff₀ hVposL]
      exact hVH'
    exact le_of_lt this
  let N := H'
  let p := (1/10:ℝ)^N
  have hp0 : 0 < p := pow_pos (by norm_num) _
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hp : ∀ y < H', p ≤ (walkProb b (highA H') falseB N y).toReal := by
    intro y hy
    exact hitProb_ge_pow b hb H' y hy
  have h1mp : 1 - p < 1 := by linarith
  obtain ⟨M, hM⟩ := exists_pow_lt_of_lt_one (show 0 < ε/2 by linarith) h1mp
  let T := (M+1) * N
  have hT : 1 ≤ T := by
    have hN : 1 ≤ N := by
      have : 0 < H' := lt_of_le_of_lt (Nat.zero_le L') hH'L
      exact this
    exact Nat.one_le_iff_ne_zero.2 (by
      intro hT0
      have := Nat.mul_eq_zero.1 hT0
      rcases this with h | h
      · omega
      · omega)
  refine ⟨T, hT, fun k => ?_⟩
  have hpow : (1-p)^(M+1) ≤ ε/2 := by
    have hle : (1-p)^(M+1) ≤ (1-p)^M :=
      pow_le_pow_of_le_one (by linarith) (by linarith) (Nat.le_succ M)
    exact le_trans hle (le_of_lt hM)
  have hhit := hitProb_mul_ge b hb H' N p (le_of_lt hp0) hp1 hp (M+1) k
  have hhit' : 1 - ε/2 ≤ (walkProb b (highA H') falseB T k).toReal := by
    have := le_trans (by linarith [hpow] : 1 - ε/2 ≤ 1 - (1-p)^(M+1)) hhit
    simpa [T] using this
  have hstage := endLow_le_of_high b hb L0 L' H H' hL0 hL' hHL hH'L T 0 k
  have hend : (walkProb b falseA (lowB H) T k).toReal ≤
      (1 - (walkProb b (highA H') falseB T k).toReal) + V (1/b) H' / V (1/b) L' := by
    simpa using hstage
  calc
    (walkProb b falseA (lowB H) T k).toReal
        ≤ (1 - (walkProb b (highA H') falseB T k).toReal) + V (1/b) H' / V (1/b) L' := hend
    _ ≤ (1 - (1 - ε/2)) + ε/2 := by linarith
    _ = ε := by ring

end

noncomputable section

lemma lowProb_mono_threshold (b : ℝ) (hb : 8 ≤ b) {L L' : ℕ} (hL : L ≤ L') :
    ∀ (m k : ℕ),
      (walkProb b (lowA L) falseB m k).toReal ≤
        (walkProb b (lowA L') falseB m k).toReal := by
  intro m
  induction m with
  | zero =>
      intro k
      by_cases hkL : k ≤ L
      · have hkL' : k ≤ L' := le_trans hkL hL
        have hA : lowA L k = true := by simp [lowA, hkL]
        have hA' : lowA L' k = true := by simp [lowA, hkL']
        have h1 := walkProb_toReal_eq_one_of_A b (lowA L) falseB 0 k hA
        have h2 := walkProb_toReal_eq_one_of_A b (lowA L') falseB 0 k hA'
        rw [h1, h2]
      · have hA : ¬ lowA L k = true := by simp [lowA, hkL]
        have hleft : (walkProb b (lowA L) falseB 0 k).toReal = 0 := by
          rw [walkProb_toReal_zero, if_neg hA]
          simp [falseB]
        rw [hleft]
        exact walkProb_toReal_nonneg b _ _ _ k
  | succ m ih =>
      intro k
      by_cases hkL : k ≤ L
      · have hkL' : k ≤ L' := le_trans hkL hL
        have hA : lowA L k = true := by simp [lowA, hkL]
        have hA' : lowA L' k = true := by simp [lowA, hkL']
        have h1 := walkProb_toReal_eq_one_of_A b (lowA L) falseB (m+1) k hA
        have h2 := walkProb_toReal_eq_one_of_A b (lowA L') falseB (m+1) k hA'
        rw [h1, h2]
      · have hA : ¬ lowA L k = true := by simp [lowA, hkL]
        have h1 : (walkProb b (lowA L) falseB (m+1) k).toReal =
            ∫ y, (walkProb b (lowA L) falseB m y).toReal ∂(stairRow b k) := by
          rw [walkProb_toReal_succ b hb _ _ m k, if_neg hA]
        by_cases hkL' : k ≤ L'
        · have hA' : lowA L' k = true := by simp [lowA, hkL']
          have h2 := walkProb_toReal_eq_one_of_A b (lowA L') falseB (m+1) k hA'
          rw [h1, h2]
          exact integral_walkProb_toReal_le_one b hb _ _ m k
        · have hA' : ¬ lowA L' k = true := by simp [lowA, hkL']
          have h2 : (walkProb b (lowA L') falseB (m+1) k).toReal =
              ∫ y, (walkProb b (lowA L') falseB m y).toReal ∂(stairRow b k) := by
            rw [walkProb_toReal_succ b hb _ _ m k, if_neg hA']
          rw [h1, h2]
          apply integral_mono_ae (integrable_walkProb_toReal b hb _ _ m k)
            (integrable_walkProb_toReal b hb _ _ m k)
          exact ae_of_all _ (fun y => ih y)

lemma drop_exists (b : ℝ) (hb : 8 ≤ b) (L0 : ℕ)
    (hL0 : ∀ k ≥ L0, 2/b ≤ drift b k) (ℓ : ℕ) (ε : ℝ) (hε : 0 < ε) :
    ∃ H > ℓ, ∀ k ≥ H, ∀ m,
      (walkProb b (lowA ℓ) falseB m k).toReal ≤ ε := by
  let L' := max ℓ L0
  have hL' : L0 ≤ L' := le_max_right _ _
  have hℓL' : ℓ ≤ L' := le_max_left _ _
  have hVposL : 0 < V (1/b) L' := V_pos _ _
  have hpos : 0 < ε * V (1/b) L' := mul_pos hε hVposL
  have hev := (tendsto_V b hb).eventually (eventually_lt_nhds hpos)
  rw [eventually_atTop] at hev
  obtain ⟨H0, hH0⟩ := hev
  let H := max H0 (L'+1)
  have hHL' : L' < H := lt_of_lt_of_le (Nat.lt_succ_self L') (le_max_right _ _)
  have hHℓ : ℓ < H := lt_of_le_of_lt hℓL' hHL'
  refine ⟨H, hHℓ, fun k hk m => ?_⟩
  have hkL' : L' < k := lt_of_lt_of_le hHL' hk
  have hmono := lowProb_mono_threshold b hb hℓL' m k
  have hlow := lowProb_toReal_le b hb L0 L' hL0 hL' m k hkL'
  have hV := V_antitone (1/b) (by positivity) hk
  have hratio : V (1/b) k / V (1/b) L' ≤ V (1/b) H / V (1/b) L' :=
    div_le_div_of_nonneg_right hV (le_of_lt hVposL)
  have hVH : V (1/b) H / V (1/b) L' ≤ ε := by
    have hVH' : V (1/b) H < ε * V (1/b) L' := hH0 H (le_max_left _ _)
    have : V (1/b) H / V (1/b) L' < ε := by
      rw [div_lt_iff₀ hVposL]
      exact hVH'
    exact le_of_lt this
  exact le_trans hmono (le_trans hlow (le_trans hratio hVH))

end

noncomputable section

def B (n : ℕ) : ℝ := 8 + n

lemma B_ge (n : ℕ) : 8 ≤ B n := by
  unfold B
  have : (0:ℝ) ≤ n := by positivity
  linarith

def L0n (n : ℕ) : ℕ := Classical.choose (exists_drift_threshold (B n) (B_ge n))

lemma L0n_spec (n : ℕ) : ∀ k ≥ L0n n, 2/B n ≤ drift (B n) k :=
  Classical.choose_spec (exists_drift_threshold (B n) (B_ge n))

def eps (n : ℕ) : ℝ := (1/2:ℝ)^(n+1)

lemma eps_pos (n : ℕ) : 0 < eps n := by
  unfold eps
  exact pow_pos (by norm_num) _

def H (n : ℕ) : ℕ :=
  Classical.choose (drop_exists (B n) (B_ge n) (L0n n) (L0n_spec n) n (eps n) (eps_pos n))

lemma H_spec (n : ℕ) :
    H n > n ∧ ∀ k ≥ H n, ∀ m,
      (walkProb (B n) (lowA n) falseB m k).toReal ≤ eps n :=
  Classical.choose_spec (drop_exists (B n) (B_ge n) (L0n n) (L0n_spec n) n (eps n) (eps_pos n))

def len (n : ℕ) : ℕ :=
  Classical.choose (reach_exists (B n) (B_ge n) (L0n n) (L0n_spec n) (H (n+1)) (eps n) (eps_pos n))

lemma len_spec (n : ℕ) :
    len n ≥ 1 ∧ ∀ k,
      (walkProb (B n) falseA (lowB (H (n+1))) (len n) k).toReal ≤ eps n :=
  Classical.choose_spec (reach_exists (B n) (B_ge n) (L0n n) (L0n_spec n) (H (n+1)) (eps n) (eps_pos n))

def T : ℕ → ℕ
  | 0 => 0
  | n+1 => T n + len n

lemma T_succ (n : ℕ) : T (n+1) = T n + len n := rfl

lemma T_strictMono : StrictMono T := by
  apply strictMono_nat_of_lt_succ
  intro n
  rw [T_succ]
  have := (len_spec n).1
  omega

lemma T_ge (n : ℕ) : n ≤ T n := by
  induction n with
  | zero => simp [T]
  | succ n ih =>
      rw [T_succ]
      have := (len_spec n).1
      omega

lemma T_tendsto : Tendsto T atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro b
  exact ⟨b, fun a ha => le_trans ha (T_ge a)⟩

end

noncomputable section

lemma exists_lt_T_succ (t : ℕ) : ∃ n, t < T (n+1) := by
  refine ⟨t, ?_⟩
  have := T_ge (t+1)
  omega

def e (t : ℕ) : ℕ := Nat.find (exists_lt_T_succ t)

lemma e_spec (t : ℕ) : t < T (e t + 1) := Nat.find_spec (exists_lt_T_succ t)

lemma e_min (t : ℕ) {n : ℕ} (hn : n < e t) : ¬ t < T (n+1) := by
  have hn' : n < Nat.find (exists_lt_T_succ t) := hn
  exact Nat.find_min (p := fun n => t < T (n+1)) (exists_lt_T_succ t) hn'


lemma e_le_of (t : ℕ) {n : ℕ} (hn : t < T (n+1)) : e t ≤ n := Nat.find_min' _ hn

lemma T_e_le (t : ℕ) : T (e t) ≤ t := by
  cases hc : e t with
  | zero => simp [T]
  | succ n =>
      have hn : n < e t := by rw [hc]; exact Nat.lt_succ_self n
      exact le_of_not_gt (e_min t hn)

lemma e_eq_of_mem (t n : ℕ) (h1 : T n ≤ t) (h2 : t < T (n+1)) : e t = n := by
  apply le_antisymm
  · exact e_le_of t h2
  · by_contra hlt
    have hlt' : e t < n := Nat.lt_of_not_ge hlt
    have h1' : e t + 1 ≤ n := hlt'
    have h2' : T (e t + 1) ≤ T n := T_strictMono.monotone h1'
    have h3 := e_spec t
    exact (not_lt_of_ge (le_trans h2' h1)) h3

lemma e_monotone : Monotone e := by
  intro s t hst
  exact e_le_of s (lt_of_le_of_lt hst (e_spec t))

lemma e_tendsto : Tendsto e atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro N
  refine ⟨T N, fun t ht => ?_⟩
  by_contra h
  have hlt : e t < N := Nat.lt_of_not_ge h
  have h1 : e t + 1 ≤ N := hlt
  have h2 := T_strictMono.monotone h1
  have h3 := e_spec t
  exact (not_lt_of_ge (le_trans h2 ht)) h3

def a (t : ℕ) : ℝ := B (e t)

lemma a_ge (t : ℕ) : 8 ≤ a t := B_ge _

lemma B_monotone : Monotone B := by
  intro i j hij
  unfold B
  have : (i:ℝ) ≤ j := Nat.cast_le.2 hij
  linarith

lemma a_monotone : Monotone a := fun s t hst => B_monotone (e_monotone hst)

lemma B_tendsto : Tendsto B atTop atTop := by
  apply tendsto_atTop_atTop.2
  intro b
  obtain ⟨N, hN⟩ := exists_nat_gt (b - 8)
  refine ⟨N, fun n hn => ?_⟩
  unfold B
  have hcast : (N:ℝ) ≤ n := Nat.cast_le.2 hn
  linarith

lemma a_tendsto : Tendsto a atTop atTop := B_tendsto.comp e_tendsto

lemma e_epoch (n : ℕ) {i : ℕ} (hi : i < len n) : e (T n + i) = n := by
  apply e_eq_of_mem
  · exact Nat.le_add_right _ _
  · rw [T_succ]
    exact Nat.add_lt_add_left hi _

lemma a_epoch (n : ℕ) {i : ℕ} (hi : i < len n) : a (T n + i) = B n := by
  unfold a
  rw [e_epoch n hi]

end

noncomputable section

lemma historyCylinder_eq_preimage_frestrictLe (x : ℕ → ℕ) (n : ℕ) :
    historyCylinder x n =
      frestrictLe (π := fun _ : ℕ => ℕ) n ⁻¹'
        {frestrictLe (π := fun _ : ℕ => ℕ) n x} := by
  ext path
  simp only [historyCylinder, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff]
  constructor
  · intro h
    funext i
    exact h i.1 (Finset.mem_Iic.1 i.2)
  · intro h t ht
    exact congrFun h ⟨t, Finset.mem_Iic.2 ht⟩

lemma historyCylinder_eq_preimage_pair (x : ℕ → ℕ) (n : ℕ) :
    historyCylinder x (n+1) =
      (fun path => (frestrictLe (π := fun _ : ℕ => ℕ) n path, path (n+1))) ⁻¹'
        {(frestrictLe (π := fun _ : ℕ => ℕ) n x, x (n+1))} := by
  ext path
  simp only [historyCylinder, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_singleton_iff,
    Prod.mk.injEq]
  constructor
  · intro h
    refine ⟨?_, h (n+1) le_rfl⟩
    funext i
    exact h i.1 (le_trans (Finset.mem_Iic.1 i.2) (Nat.le_succ n))
  · intro h t ht
    by_cases h1 : t ≤ n
    · exact congrFun h.1 ⟨t, Finset.mem_Iic.2 h1⟩
    · have ht' : t = n+1 := by omega
      rw [ht']
      exact h.2

def epochKernel (a : ℕ → ℝ) (n : ℕ) : Kernel (Π i : Finset.Iic n, ℕ) ℕ :=
  Kernel.comap (stairKernel (a n))
    (fun h => h ⟨n, Finset.mem_Iic.2 le_rfl⟩) (measurable_pi_apply _)

lemma epochKernel_apply (a : ℕ → ℝ) (n : ℕ) (h : Π i : Finset.Iic n, ℕ) :
    epochKernel a n h = stairKernel (a n) (h ⟨n, Finset.mem_Iic.2 le_rfl⟩) := rfl

end

noncomputable section

open ProbabilityTheory.Kernel

set_option maxHeartbeats 1000000 in
lemma stairPathLaw_exists (a : ℕ → ℝ) (ha : ∀ t, 8 ≤ a t) :
    ∃ μ : Measure (ℕ → ℕ), IsStairPathLaw a μ := by
  let κ : (n : ℕ) → Kernel (Π i : Finset.Iic n, ℕ) ℕ := fun n => epochKernel a n
  haveI hstair : ∀ n, IsMarkovKernel (stairKernel (a n)) :=
    fun n => ⟨fun k => isProbabilityMeasure_stairRow _ (ha n) k⟩
  haveI hκ : ∀ n, IsMarkovKernel (κ n) := fun n => by
    dsimp [κ, epochKernel]
    infer_instance
  let μ : Measure (ℕ → ℕ) := trajMeasure (Measure.dirac 0) κ
  haveI hprob : IsProbabilityMeasure μ := by dsimp [μ]; infer_instance
  have hset : {path : ℕ → ℕ | path 0 = 0} = historyCylinder (fun _ => 0) 0 := by
    ext path
    simp only [Set.mem_setOf_eq, historyCylinder]
    constructor
    · intro h t ht
      have ht0 : t = 0 := le_antisymm ht (Nat.zero_le _)
      rw [ht0]
      exact h
    · intro h
      exact h 0 le_rfl
  have hf0 : (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 => ℕ)).symm 0 =
      frestrictLe (π := fun _ : ℕ => ℕ) 0 (fun _ : ℕ => 0) := by
    funext i
    rfl
  have hmap0 : μ.map (frestrictLe (π := fun _ : ℕ => ℕ) 0) =
      (Measure.dirac 0).map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 => ℕ)).symm := by
    dsimp [μ, trajMeasure]
    rw [Measure.map_comp _ _ (measurable_frestrictLe 0), traj_map_frestrictLe, partialTraj_self]
    exact Measure.id_comp
  have hν : ((Measure.dirac 0).map (MeasurableEquiv.piUnique (fun i : Finset.Iic 0 => ℕ)).symm)
        {frestrictLe (π := fun _ : ℕ => ℕ) 0 (fun _ : ℕ => 0)} = 1 := by
    rw [Measure.map_apply (MeasurableEquiv.piUnique _).symm.measurable (measurableSet_singleton _)]
    apply Measure.dirac_apply_of_mem
    simp only [Set.mem_preimage, Set.mem_singleton_iff]
    exact hf0
  have hcyl0 : μ (historyCylinder (fun _ => 0) 0) = 1 := by
    rw [historyCylinder_eq_preimage_frestrictLe (fun _ => 0) 0,
      ← Measure.map_apply (measurable_frestrictLe 0) (measurableSet_singleton _), hmap0, hν]
  refine ⟨μ, hprob, ?_, ?_⟩
  · rw [hset]
    exact hcyl0
  · intro n x
    have hpair : Measurable (fun path : ℕ → ℕ =>
        (frestrictLe (π := fun _ : ℕ => ℕ) n path, path (n+1))) :=
      (measurable_frestrictLe n).prodMk (measurable_pi_apply _)
    have hmappair : μ (historyCylinder x (n+1)) =
        (μ.map (fun path : ℕ → ℕ =>
          (frestrictLe (π := fun _ : ℕ => ℕ) n path, path (n+1))))
          {(frestrictLe (π := fun _ : ℕ => ℕ) n x, x (n+1))} := by
      rw [historyCylinder_eq_preimage_pair x n, ← Measure.map_apply hpair (measurableSet_singleton _)]
    have hmapcyl : (μ.map (frestrictLe (π := fun _ : ℕ => ℕ) n))
          {frestrictLe (π := fun _ : ℕ => ℕ) n x} = μ (historyCylinder x n) := by
      rw [Measure.map_apply (measurable_frestrictLe n) (measurableSet_singleton _),
        historyCylinder_eq_preimage_frestrictLe]
    have hmap_eq : (μ.map (frestrictLe (π := fun _ : ℕ => ℕ) n)) ⊗ₘ κ n =
        μ.map (fun path : ℕ → ℕ =>
          (frestrictLe (π := fun _ : ℕ => ℕ) n path, path (n+1))) := by
      dsimp [μ]
      exact map_frestrictLe_trajMeasure_compProd_eq_map_trajMeasure
        (X := fun _ : ℕ => ℕ) (μ₀ := Measure.dirac 0) (κ := κ) (a := n)
    have hκx : κ n (frestrictLe (π := fun _ : ℕ => ℕ) n x) = stairKernel (a n) (x n) := by
      dsimp [κ, epochKernel]
    calc
      μ (historyCylinder x (n+1))
          = (μ.map (fun path : ℕ → ℕ =>
              (frestrictLe (π := fun _ : ℕ => ℕ) n path, path (n+1))))
              {(frestrictLe (π := fun _ : ℕ => ℕ) n x, x (n+1))} := hmappair
      _ = ((μ.map (frestrictLe (π := fun _ : ℕ => ℕ) n)) ⊗ₘ κ n)
              {(frestrictLe (π := fun _ : ℕ => ℕ) n x, x (n+1))} := by rw [hmap_eq]
      _ = ((μ.map (frestrictLe (π := fun _ : ℕ => ℕ) n)) ⊗ₘ κ n)
              ({frestrictLe (π := fun _ : ℕ => ℕ) n x} ×ˢ {x (n+1)}) := by
                rw [singleton_prod_singleton]
      _ = ∫⁻ h in {frestrictLe (π := fun _ : ℕ => ℕ) n x}, κ n h {x (n+1)}
              ∂(μ.map (frestrictLe (π := fun _ : ℕ => ℕ) n)) := by
                rw [Measure.compProd_apply_prod (measurableSet_singleton _) (measurableSet_singleton _)]
      _ = κ n (frestrictLe (π := fun _ : ℕ => ℕ) n x) {x (n+1)} *
              (μ.map (frestrictLe (π := fun _ : ℕ => ℕ) n))
                {frestrictLe (π := fun _ : ℕ => ℕ) n x} := by
                rw [lintegral_singleton]
      _ = stairKernel (a n) (x n) {x (n+1)} * μ (historyCylinder x n) := by
                rw [hmapcyl, hκx]
      _ = μ (historyCylinder x n) * stairKernel (a n) (x n) {x (n+1)} := mul_comm _ _

end

noncomputable section

lemma walkProb_le_ofReal {b : ℝ} (hb : 8 ≤ b) (A B : ℕ → Bool) (m k : ℕ) {ε : ℝ}
    (h : (walkProb b A B m k).toReal ≤ ε) :
    walkProb b A B m k ≤ ENNReal.ofReal ε := by
  rw [← ENNReal.ofReal_toReal (walkProb_ne_top b hb A B m k)]
  exact ENNReal.ofReal_le_ofReal h

lemma FHEvent_falseA_lowB_mem (s m H' : ℕ) (path : ℕ → ℕ) :
    path ∈ FHEvent s m falseA (lowB H') ↔ path (s+m) < H' := by
  simp [FHEvent, falseA, lowB]

lemma FHEvent_lowA_falseB_mem (s m ℓ : ℕ) (path : ℕ → ℕ) :
    path ∈ FHEvent s m (lowA ℓ) falseB ↔ ∃ t ∈ Finset.Icc s (s+m), path t ≤ ℓ := by
  simp [FHEvent, lowA, falseB]

def ReachSet (n : ℕ) : Set (ℕ → ℕ) := FHEvent (T n) (len n) falseA (lowB (H (n+1)))

def DropSet (n : ℕ) : Set (ℕ → ℕ) :=
  {path | H n ≤ path (T n) ∧ ∃ t ∈ Finset.Icc (T n) (T (n+1)), path t ≤ n}

lemma DropSet_eq (n : ℕ) : DropSet n =
    {path : ℕ → ℕ | H n ≤ path (T n)} ∩ FHEvent (T n) (len n) (lowA n) falseB := by
  ext path
  constructor
  · intro h
    refine ⟨h.1, (FHEvent_lowA_falseB_mem _ _ _ _).2 ?_⟩
    obtain ⟨t, ht, htp⟩ := h.2
    exact ⟨t, by rwa [T_succ] at ht, htp⟩
  · intro h
    refine ⟨h.1, ?_⟩
    obtain ⟨t, ht, htp⟩ := (FHEvent_lowA_falseB_mem _ _ _ _).1 h.2
    exact ⟨t, by rwa [← T_succ] at ht, htp⟩

lemma measurableSet_DropSet (n : ℕ) : MeasurableSet (DropSet n) := by
  rw [DropSet_eq]
  exact ((measurable_pi_apply (T n)) (MeasurableSet.of_discrete)).inter
    (measurableSet_FHEvent _ _ _ _)

lemma measure_ReachSet_le {μ : Measure (ℕ → ℕ)} (hlaw : IsStairPathLaw a μ) (n : ℕ) :
    μ (ReachSet n) ≤ ENNReal.ofReal (eps n) := by
  dsimp [ReachSet]
  apply measure_FHEvent_le hlaw (B_ge n) falseA (lowB (H (n+1))) (T n) (len n)
    (fun i hi => a_epoch n hi) _
  intro k
  exact walkProb_le_ofReal (B_ge n) falseA (lowB (H (n+1))) (len n) k ((len_spec n).2 k)

lemma measure_DropSet_le {μ : Measure (ℕ → ℕ)} (hlaw : IsStairPathLaw a μ) (n : ℕ) :
    μ (DropSet n) ≤ ENNReal.ofReal (eps n) := by
  apply measure_le_of_cylinder_bound hlaw.1 (T n) (DropSet n) (measurableSet_DropSet n) _
  intro x
  by_cases hx : H n ≤ histExt (T n) x (T n)
  · have hset : historyCylinder (histExt (T n) x) (T n) ∩ DropSet n =
        historyCylinder (histExt (T n) x) (T n) ∩ FHEvent (T n) (len n) (lowA n) falseB := by
      ext path
      constructor
      · intro h
        refine ⟨h.1, (FHEvent_lowA_falseB_mem _ _ _ _).2 ?_⟩
        obtain ⟨t, ht, htp⟩ := h.2.2
        exact ⟨t, by rwa [T_succ] at ht, htp⟩
      · intro h
        refine ⟨h.1, ?_, ?_⟩
        · have hp := h.1 (T n) le_rfl
          rw [hp]
          exact hx
        · obtain ⟨t, ht, htp⟩ := (FHEvent_lowA_falseB_mem _ _ _ _).1 h.2
          exact ⟨t, by rwa [← T_succ] at ht, htp⟩
    have hfact := measure_inter_cylinder_FHEvent hlaw (B_ge n) (lowA n) falseB (len n) (T n)
      (histExt (T n) x) (fun i hi => a_epoch n hi)
    have hbound := walkProb_le_ofReal (B_ge n) (lowA n) falseB (len n) (histExt (T n) x (T n))
      ((H_spec n).2 _ hx (len n))
    calc
      μ (historyCylinder (histExt (T n) x) (T n) ∩ DropSet n)
          = μ (historyCylinder (histExt (T n) x) (T n) ∩ FHEvent (T n) (len n) (lowA n) falseB) := by
            rw [hset]
      _ = μ (historyCylinder (histExt (T n) x) (T n)) *
            walkProb (B n) (lowA n) falseB (len n) (histExt (T n) x (T n)) := hfact
      _ ≤ μ (historyCylinder (histExt (T n) x) (T n)) * ENNReal.ofReal (eps n) :=
            mul_le_mul_of_nonneg_left hbound (by positivity)
  · have hdis : historyCylinder (histExt (T n) x) (T n) ∩ DropSet n = ∅ := by
      apply Set.eq_empty_iff_forall_notMem.2
      intro path h
      apply hx
      have hp := h.1 (T n) le_rfl
      rw [← hp]
      exact h.2.1
    rw [hdis, measure_empty]
    exact zero_le

end

noncomputable section

lemma e_ge_of_T_le {t n : ℕ} (h : T n ≤ t) : n ≤ e t := by
  by_contra hlt
  have hlt' : e t < n := Nat.lt_of_not_ge hlt
  have h1 : e t + 1 ≤ n := hlt'
  have h2 := T_strictMono.monotone h1
  have h3 := e_spec t
  exact (not_lt_of_ge (le_trans h2 h)) h3

lemma summable_eps : Summable eps := by
  have h := (summable_geometric_of_lt_one (r := (1/2:ℝ)) (by norm_num) (by norm_num)).mul_left (1/2)
  exact h.congr (fun n => by unfold eps; rw [pow_succ]; ring)

lemma tsum_ofReal_eps_ne_top : (∑' n, ENNReal.ofReal (eps n)) ≠ ∞ := by
  rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => le_of_lt (eps_pos n)) summable_eps]
  exact ENNReal.ofReal_ne_top

end

end Src.S_arxiv_1808_10121

open Src.S_arxiv_1808_10121

set_option maxHeartbeats 1000000 in
theorem Task.claim_holds : Src.S_arxiv_1808_10121.Claim := by
  obtain ⟨μ, hlaw⟩ := stairPathLaw_exists a a_ge
  have hsumR : (∑' n, μ (ReachSet n)) ≠ ∞ := by
    have hle : (∑' n, μ (ReachSet n)) ≤ ∑' n, ENNReal.ofReal (eps n) :=
      ENNReal.tsum_le_tsum (fun n => measure_ReachSet_le hlaw n)
    exact ne_top_of_le_ne_top tsum_ofReal_eps_ne_top hle
  have hsumD : (∑' n, μ (DropSet n)) ≠ ∞ := by
    have hle : (∑' n, μ (DropSet n)) ≤ ∑' n, ENNReal.ofReal (eps n) :=
      ENNReal.tsum_le_tsum (fun n => measure_DropSet_le hlaw n)
    exact ne_top_of_le_ne_top tsum_ofReal_eps_ne_top hle
  have hR := ae_eventually_notMem hsumR
  have hD := ae_eventually_notMem hsumD
  refine ⟨a, μ, a_ge, a_monotone, a_tendsto, hlaw, ?_⟩
  filter_upwards [hR, hD] with path hRpath hDpath
  obtain ⟨N1, hN1⟩ := eventually_atTop.1 hRpath
  obtain ⟨N2, hN2⟩ := eventually_atTop.1 hDpath
  have hreach : ∀ n ≥ N1, H (n+1) ≤ path (T (n+1)) := by
    intro n hn
    have hnot : path ∉ FHEvent (T n) (len n) falseA (lowB (H (n+1))) := hN1 n hn
    have hnotlt : ¬ path (T n + len n) < H (n+1) := by
      intro hlt
      exact hnot ((FHEvent_falseA_lowB_mem _ _ _ _).2 hlt)
    have hle : H (n+1) ≤ path (T n + len n) := le_of_not_gt hnotlt
    rwa [← T_succ] at hle
  have hdrop : ∀ n ≥ N2, H n ≤ path (T n) → ∀ t ∈ Finset.Icc (T n) (T (n+1)), n < path t := by
    intro n hn hH t ht
    by_contra hlt
    have hle : path t ≤ n := le_of_not_gt hlt
    exact hN2 n hn ⟨hH, t, ht, hle⟩
  apply tendsto_atTop_atTop.2
  intro M
  refine ⟨T (max (max (N1+1) N2) M), fun t ht => ?_⟩
  have hn0 : max (max (N1+1) N2) M ≤ e t := e_ge_of_T_le ht
  have hn1 : 1 ≤ e t := by omega
  have hnN1 : N1 ≤ e t - 1 := by omega
  have hnN2 : N2 ≤ e t := by omega
  have hnM : M ≤ e t := by omega
  have hreachn := hreach (e t - 1) hnN1
  have hn_eq : e t - 1 + 1 = e t := Nat.sub_add_cancel hn1
  rw [hn_eq] at hreachn
  have hmem : t ∈ Finset.Icc (T (e t)) (T (e t + 1)) :=
    Finset.mem_Icc.2 ⟨T_e_le t, le_of_lt (e_spec t)⟩
  have hgt : e t < path t := hdrop (e t) hnN2 hreachn t hmem
  exact le_trans hnM (le_of_lt hgt)

/-! ## Bridge to the merged statement -/

namespace Src.S_arxiv_1808_10121.Bridge

open Filter MeasureTheory ProbabilityTheory
open scoped ENNReal

/-- Verbatim copies of the private definitions of the merged statement; they are definitionally
equal to the originals, which cannot be named from this file. -/
noncomputable def upWeight (x : ℕ) : ℝ :=
  1 / ((x / 2 + 1 : ℕ) : ℝ) ^ 2

noncomputable def upTransition (a : ℝ) (x y : ℕ) : ℝ≥0∞ :=
  let up := (1 / 2 + 4 / a) * (upWeight (x + 1) / (upWeight x + upWeight (x + 1)))
  let down := if x = 0 then 0 else
    (1 / 2 - 4 / a) * (upWeight (x - 1) / (upWeight x + upWeight (x - 1)))
  ENNReal.ofReal (if y = x then 1 - up - down else
    if y = x + 1 then up else if y + 1 = x then down else 0)

def UpHasStairLaw (a : ℕ → ℝ) (μ : Measure (ℕ → ℕ)) : Prop :=
  ∀ (n : ℕ) (segment : Fin (n + 1) → ℕ),
    μ {path | ∀ i : Fin (n + 1), path i.val = segment i} =
      if segment 0 = 0 then
        ∏ i : Fin n, upTransition (a (i.val + 1)) (segment i.castSucc) (segment i.succ)
      else 0

lemma up_fraction (x : ℕ) :
    upWeight (x + 1) / (upWeight x + upWeight (x + 1)) = upFraction x := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' x
  · have h0 : 2 * m / 2 = m := by omega
    have h1 : (2 * m + 1) / 2 = m := by omega
    have hp : 2 * m % 2 = 0 := by omega
    simp only [upWeight, upFraction, h0, h1, hp, if_true]
    have hc : (0:ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    field_simp
    ring
  · have h1 : (2 * m + 1) / 2 = m := by omega
    have h2 : (2 * m + 1 + 1) / 2 = m + 1 := by omega
    have hp : (2 * m + 1) % 2 = 1 := by omega
    simp only [upWeight, upFraction, resampleSecond, h1, h2, hp, one_ne_zero, if_false]
    push_cast
    field_simp
    ring

lemma down_fraction (x : ℕ) (hx : x ≠ 0) :
    upWeight (x - 1) / (upWeight x + upWeight (x - 1)) = downFraction x := by
  obtain ⟨m, rfl | rfl⟩ := Nat.even_or_odd' x
  · obtain _ | j := m
    · exact absurd rfl hx
    have h0 : 2 * (j + 1) / 2 = j + 1 := by omega
    have h1 : 2 * (j + 1) - 1 = 2 * j + 1 := by omega
    have h2 : (2 * j + 1) / 2 = j := by omega
    have hp : 2 * (j + 1) % 2 = 0 := by omega
    simp only [upWeight, downFraction, resampleSecond, h0, h1, h2, hp, hx, if_true, if_false]
    push_cast
    field_simp
    ring
  · have h0 : 2 * m / 2 = m := by omega
    have h1 : 2 * m + 1 - 1 = 2 * m := by omega
    have h2 : (2 * m + 1) / 2 = m := by omega
    have hp : (2 * m + 1) % 2 = 1 := by omega
    simp only [upWeight, downFraction, h0, h1, h2, hp, hx, one_ne_zero, if_false]
    have hc : (0:ℝ) < ((m + 1 : ℕ) : ℝ) ^ 2 := by positivity
    field_simp
    ring

lemma kernel_singleton (b : ℝ) (x y : ℕ) :
    (stairKernel b x) {y} = upTransition b x y := by
  have hup := up_fraction x
  have hdown : (if x = 0 then (0:ℝ) else
      (1 / 2 - 4 / b) * (upWeight (x - 1) / (upWeight x + upWeight (x - 1)))) =
      (1 / 2 - 4 / b) * downFraction x := by
    split_ifs with hx
    · simp [hx, downFraction]
    · rw [down_fraction x hx]
  change stairRow b x {y} = _
  simp only [stairRow, upTransition, hup, hdown, Measure.add_apply, Measure.smul_apply,
    Measure.dirac_apply, smul_eq_mul, Set.indicator_apply, Set.mem_singleton_iff, Pi.one_apply]
  by_cases hyx : y = x
  · subst hyx
    by_cases h0 : y = 0
    · subst h0
      simp [downFraction]
    · have h1 : y - 1 ≠ y := by omega
      simp [h1]
      congr 1
      ring
  · by_cases hy1 : y = x + 1
    · subst hy1
      have h1 : x - 1 ≠ x + 1 := by omega
      simp [h1]
    · by_cases hy2 : y + 1 = x
      · subst hy2
        have h1 : y + 1 + 1 ≠ y := by omega
        have h2 : y ≠ y + 1 + 1 := by omega
        simp [h1, h2]
      · have h1 : x - 1 ≠ y := by omega
        have h2 : x + 1 ≠ y := by omega
        have h3 : x ≠ y := by omega
        simp [hyx, hy1, hy2, h1, h2, h3]

lemma cylinder_prod {a : ℕ → ℝ} {μ : Measure (ℕ → ℕ)} (hlaw : IsStairPathLaw a μ)
    (x : ℕ → ℕ) (n : ℕ) :
    μ (historyCylinder x n) =
      if x 0 = 0 then ∏ i ∈ Finset.range n, (stairKernel (a i) (x i)) {x (i + 1)} else 0 := by
  obtain ⟨hprob, h0, hstep⟩ := hlaw
  induction n with
  | zero =>
    have hc : historyCylinder x 0 = {path | path 0 = x 0} := by
      ext path
      simp [historyCylinder]
    rw [hc]
    split_ifs with hx
    · rw [hx, Finset.prod_range_zero]
      exact h0
    · refine le_antisymm ?_ bot_le
      have hm : MeasurableSet {path : ℕ → ℕ | path 0 = 0} :=
        (measurableSet_singleton 0).preimage (measurable_pi_apply 0)
      have hsub : {path : ℕ → ℕ | path 0 = x 0} ⊆ {path | path 0 = 0}ᶜ := by
        intro path hp hp0
        exact hx (hp.symm.trans hp0)
      calc μ {path | path 0 = x 0} ≤ μ {path | path 0 = 0}ᶜ := measure_mono hsub
        _ = 0 := (prob_compl_eq_zero_iff hm).2 h0
  | succ n ih =>
    rw [hstep, ih]
    split_ifs with hx
    · rw [Finset.prod_range_succ]
    · rw [zero_mul]

lemma upLaw {a : ℕ → ℝ} {μ : Measure (ℕ → ℕ)} (hlaw : IsStairPathLaw a μ) :
    UpHasStairLaw (fun n => a (n - 1)) μ := by
  intro n segment
  let x : ℕ → ℕ := fun t => if h : t < n + 1 then segment ⟨t, h⟩ else 0
  have hset : {path : ℕ → ℕ | ∀ i : Fin (n + 1), path i.val = segment i} =
      historyCylinder x n := by
    ext path
    simp only [Set.mem_ofPred_eq, historyCylinder]
    constructor
    · intro h t ht
      have ht' : t < n + 1 := Nat.lt_succ_of_le ht
      simp only [x, dif_pos ht']
      exact h ⟨t, ht'⟩
    · intro h i
      have hi := h i.val (Nat.le_of_lt_succ i.isLt)
      simp only [x, dif_pos i.isLt] at hi
      exact hi
  have hx0 : x 0 = segment 0 := by simp [x]
  rw [hset, cylinder_prod hlaw x n, hx0]
  congr 1
  rw [← Fin.prod_univ_eq_prod_range (fun i => (stairKernel (a i) (x i)) {x (i + 1)}) n]
  refine Finset.prod_congr rfl fun i _ => ?_
  have h1 : x i.val = segment i.castSucc := by
    simp only [x, dif_pos (show i.val < n + 1 by omega)]
    rfl
  have h2 : x (i.val + 1) = segment i.succ := by
    simp only [x, dif_pos (show i.val + 1 < n + 1 by omega)]
    rfl
  rw [kernel_singleton, h1, h2]
  simp only [Nat.add_sub_cancel]

end Src.S_arxiv_1808_10121.Bridge

open Filter MeasureTheory Src.S_arxiv_1808_10121 Src.S_arxiv_1808_10121.Bridge in
theorem OMA.solution : type_of% @OMA.S_arxiv_1808_10121.main := by
  obtain ⟨a, μ, ha, hmono, htend, hlaw, hae⟩ := Task.claim_holds
  have := hlaw.1
  refine ⟨fun n => a (n - 1), fun n => ha _, fun s t hst => hmono (Nat.sub_le_sub_right hst 1),
    htend.comp (tendsto_sub_atTop_nat 1), μ, hlaw.1, upLaw hlaw, ?_⟩
  rw [measure_congr (ae_eq_univ.2 (mem_ae_iff.1 hae)), measure_univ]
