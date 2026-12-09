import OMAStatements.S_mo_478453
import Mathlib

open MeasureTheory Set Filter OMA.S_mo_478453

theorem OMA.aux_cont_mo_478453 (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (n : ℕ) :
    Continuous (affineMax l c n) := by
  induction n with
  | zero => exact (l 0).continuous.add continuous_const
  | succ n ih => exact ih.max ((l (n + 1)).continuous.add continuous_const)

theorem OMA.aux_convex_mo_478453 (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (n : ℕ) :
    ConvexOn ℝ univ (affineMax l c n) := by
  have haff : ∀ i, ConvexOn ℝ univ (fun x : Plane => l i x + c i) := fun i =>
    ((l i).toLinearMap.convexOn convex_univ).add (convexOn_const (c i) convex_univ)
  induction n with
  | zero => exact haff 0
  | succ n ih => exact ih.sup (haff (n + 1))

theorem OMA.aux_growth_mo_478453 (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (n : ℕ) :
    LinearGrowth (affineMax l c n) := by
  have haff : ∀ i x, |l i x + c i| ≤ (‖l i‖ + |c i|) * (1 + ‖x‖) := by
    intro i x
    have h1 : |l i x| ≤ ‖l i‖ * ‖x‖ := by
      have := (l i).le_opNorm x
      rwa [Real.norm_eq_abs] at this
    have h2 : 0 ≤ ‖l i‖ := norm_nonneg _
    have h3 : 0 ≤ ‖x‖ := norm_nonneg _
    have h4 : 0 ≤ |c i| := abs_nonneg _
    calc |l i x + c i| ≤ |l i x| + |c i| := abs_add_le _ _
      _ ≤ ‖l i‖ * ‖x‖ + |c i| := by linarith
      _ ≤ (‖l i‖ + |c i|) * (1 + ‖x‖) := by nlinarith
  induction n with
  | zero => exact ⟨_, by positivity, haff 0⟩
  | succ n ih =>
    obtain ⟨C, hC, hCb⟩ := ih
    refine ⟨max C (‖l (n + 1)‖ + |c (n + 1)|), le_max_of_le_left hC, fun x => ?_⟩
    have h1 := hCb x
    have h2 := haff (n + 1) x
    have h5 : 0 ≤ 1 + ‖x‖ := by positivity
    calc |affineMax l c (n + 1) x|
        = |max (affineMax l c n x) (l (n + 1) x + c (n + 1))| := rfl
      _ ≤ max |affineMax l c n x| |l (n + 1) x + c (n + 1)| := abs_max_le_max_abs_abs
      _ ≤ max (C * (1 + ‖x‖)) ((‖l (n + 1)‖ + |c (n + 1)|) * (1 + ‖x‖)) := max_le_max h1 h2
      _ = max C (‖l (n + 1)‖ + |c (n + 1)|) * (1 + ‖x‖) := (max_mul_of_nonneg _ _ h5).symm

theorem OMA.aux_int_mo_478453 (μ : Measure Plane) [IsProbabilityMeasure μ]
    (hμ : Integrable (fun x : Plane => ‖x‖) μ) (g : Plane → ℝ) (hg : Continuous g)
    (hgr : LinearGrowth g) : Integrable g μ := by
  obtain ⟨C, hC, hCb⟩ := hgr
  have hb : Integrable (fun x : Plane => C * (1 + ‖x‖)) μ :=
    ((integrable_const 1).add hμ).const_mul C
  refine hb.mono' hg.aestronglyMeasurable (Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact hCb x

theorem OMA.aux_le_mo_478453 (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (n : ℕ) (x : Plane) :
    ∀ i ≤ n, l i x + c i ≤ affineMax l c n x := by
  induction n with
  | zero => intro i hi; rw [Nat.le_zero.1 hi]; rfl
  | succ n ih =>
    intro i hi
    rcases Nat.lt_or_eq_of_le hi with h | h
    · exact (ih i (Nat.lt_succ_iff.1 h)).trans (le_max_left _ _)
    · rw [h]; exact le_max_right _ _

theorem OMA.aux_mono_mo_478453 (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (x : Plane) :
    Monotone (fun n => affineMax l c n x) :=
  monotone_nat_of_le_succ fun n => le_max_left _ _

theorem OMA.aux_ub_mo_478453 (l : ℕ → Plane →L[ℝ] ℝ) (c : ℕ → ℝ) (f : Plane → ℝ)
    (hle : ∀ i x, l i x + c i ≤ f x) (n : ℕ) (x : Plane) : affineMax l c n x ≤ f x := by
  induction n with
  | zero => exact hle 0 x
  | succ n ih => exact max_le ih (hle (n + 1) x)

theorem OMA.solution : type_of% @OMA.S_mo_478453.main := by
  intro μ ν _ _ hμ hν
  constructor
  · intro h l c n
    exact h _ (OMA.aux_convex_mo_478453 l c n) (OMA.aux_growth_mo_478453 l c n)
  · intro h f hf hfg
    have hfc : Continuous f := continuousOn_univ.1 (hf.continuousOn isOpen_univ)
    obtain ⟨l, c, hle, hsup⟩ := hf.real_univ_sSup_of_nat_affine_eq hfc.lowerSemicontinuous
    have hle' : ∀ i x, l i x + c i ≤ f x := fun i x => hle i x
    have hsupx : ∀ x, ⨆ i, (l i x + c i) = f x := by
      intro x
      have := congrFun hsup x
      rw [iSup_apply] at this
      exact this
    have hlim : ∀ x, Tendsto (fun n => affineMax l c n x) atTop (nhds (f x)) := by
      intro x
      have hbdd : BddAbove (range fun n => affineMax l c n x) :=
        ⟨f x, by rintro _ ⟨n, rfl⟩; exact OMA.aux_ub_mo_478453 l c f hle' n x⟩
      have ht := tendsto_atTop_ciSup (OMA.aux_mono_mo_478453 l c x) hbdd
      have heq : (⨆ n, affineMax l c n x) = f x := by
        apply le_antisymm
        · exact ciSup_le fun n => OMA.aux_ub_mo_478453 l c f hle' n x
        · rw [← hsupx x]
          apply ciSup_le
          intro i
          exact (OMA.aux_le_mo_478453 l c i x i le_rfl).trans (le_ciSup hbdd i)
      rwa [heq] at ht
    obtain ⟨Cf, hCf, hCfb⟩ := hfg
    let bound : Plane → ℝ := fun x => Cf * (1 + ‖x‖) + (‖l 0‖ + |c 0|) * (1 + ‖x‖)
    have hbound : ∀ n x, ‖affineMax l c n x‖ ≤ bound x := by
      intro n x
      have h1 := OMA.aux_le_mo_478453 l c n x 0 (Nat.zero_le _)
      have h2 := OMA.aux_ub_mo_478453 l c f hle' n x
      have h3 := hCfb x
      have h4 : |l 0 x + c 0| ≤ (‖l 0‖ + |c 0|) * (1 + ‖x‖) := by
        have := (OMA.aux_growth_mo_478453 l c 0)
        have h1' : |l 0 x| ≤ ‖l 0‖ * ‖x‖ := by
          have := (l 0).le_opNorm x
          rwa [Real.norm_eq_abs] at this
        have : 0 ≤ ‖l 0‖ := norm_nonneg _
        have : 0 ≤ ‖x‖ := norm_nonneg _
        have : 0 ≤ |c 0| := abs_nonneg _
        calc |l 0 x + c 0| ≤ |l 0 x| + |c 0| := abs_add_le _ _
          _ ≤ (‖l 0‖ + |c 0|) * (1 + ‖x‖) := by nlinarith
      rw [Real.norm_eq_abs, abs_le]
      simp only [bound]
      constructor
      · have := neg_abs_le (l 0 x + c 0)
        have : 0 ≤ Cf * (1 + ‖x‖) := by positivity
        linarith
      · have := le_abs_self (f x)
        have : 0 ≤ (‖l 0‖ + |c 0|) * (1 + ‖x‖) := by positivity
        linarith
    have hconv : ∀ (m : Measure Plane) [IsProbabilityMeasure m],
        Integrable (fun x : Plane => ‖x‖) m →
        Tendsto (fun n => ∫ x, affineMax l c n x ∂m) atTop (nhds (∫ x, f x ∂m)) := by
      intro m _ hm
      apply tendsto_integral_of_dominated_convergence bound
      · intro n; exact (OMA.aux_cont_mo_478453 l c n).aestronglyMeasurable
      · exact (((integrable_const 1).add hm).const_mul Cf).add
          (((integrable_const 1).add hm).const_mul _)
      · intro n; exact Eventually.of_forall (hbound n)
      · exact Eventually.of_forall hlim
    exact le_of_tendsto_of_tendsto' (hconv μ hμ) (hconv ν hν) (fun n => h l c n)
