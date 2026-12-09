import OMAStatements.S_mo_506155
import Mathlib

/-!
# Proof of OMA.S_mo_506155.main

Given any Picard iteration operator `T : C([a, b], ℝ) → C([a, b], ℝ)` that is a
`k`-contraction (`k < 1`) with respect to the standard uniform metric `dist`, we
equip `Paths a b` with the modified metric

`d'(u, v) := dist u v + (if u a₀ = v a₀ then 0 else 1)`

where `a₀ = ⟨a, left_mem_Icc.mpr hab⟩ ∈ [a, b]`.
* Splitting `Paths a b` into discrete evaluation fibers `{u | u a₀ = c}` gives a
  complete metric space whose induced topology is strictly finer than the
  uniform topology (`{u | u a₀ = 0}` is `d'`-open but not uniformly open).
* Because every Picard iterate satisfies `(T u) a₀ = y₀`, the discrete penalty
  vanishes identically on pairs `(T u, T v)`, so `T` remains `k`-contracting for `d'`.
-/

namespace OMA.Proof_mo_506155

open OMA.S_mo_506155 Set Filter
open scoped Topology NNReal

private lemma picard_apply_left (f : ℝ → ℝ → ℝ) (a y₀ : ℝ) (u : ℝ → ℝ) :
    ODE.picard f a y₀ u a = y₀ := by
  simp [ODE.picard]

private noncomputable def evalDiscreteDist {a b : ℝ} (hab : a ≤ b)
    (u v : Paths a b) : ℝ :=
  let a₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩
  dist u v + if u a₀ = v a₀ then 0 else 1

private lemma evalDiscreteDist_self {a b : ℝ} (hab : a ≤ b) (u : Paths a b) :
    evalDiscreteDist hab u u = 0 := by
  simp [evalDiscreteDist]

private lemma evalDiscreteDist_comm {a b : ℝ} (hab : a ≤ b) (u v : Paths a b) :
    evalDiscreteDist hab u v = evalDiscreteDist hab v u := by
  simp only [evalDiscreteDist, dist_comm, eq_comm]

private lemma evalDiscreteDist_triangle {a b : ℝ} (hab : a ≤ b) (u v w : Paths a b) :
    evalDiscreteDist hab u w ≤ evalDiscreteDist hab u v + evalDiscreteDist hab v w := by
  let a₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have h1 : dist u w ≤ dist u v + dist v w := dist_triangle u v w
  have h2 : (if u a₀ = w a₀ then (0 : ℝ) else 1) ≤
      (if u a₀ = v a₀ then 0 else 1) + (if v a₀ = w a₀ then 0 else 1) := by
    by_cases huw : u a₀ = w a₀
    · rw [if_pos huw]
      have hA : (0 : ℝ) ≤ if u a₀ = v a₀ then 0 else 1 := by split_ifs <;> norm_num
      have hB : (0 : ℝ) ≤ if v a₀ = w a₀ then 0 else 1 := by split_ifs <;> norm_num
      linarith
    · rw [if_neg huw]
      by_cases huv : u a₀ = v a₀
      · have hvw : v a₀ ≠ w a₀ := fun h => huw (huv.trans h)
        rw [if_pos huv, if_neg hvw]
        norm_num
      · rw [if_neg huv]
        have hB : (0 : ℝ) ≤ if v a₀ = w a₀ then 0 else 1 := by split_ifs <;> norm_num
        linarith
  change dist u w + (if u a₀ = w a₀ then 0 else 1) ≤
    (dist u v + (if u a₀ = v a₀ then 0 else 1)) +
      (dist v w + (if v a₀ = w a₀ then 0 else 1))
  linarith

private lemma eq_of_evalDiscreteDist_eq_zero {a b : ℝ} (hab : a ≤ b)
    {u v : Paths a b} (h : evalDiscreteDist hab u v = 0) : u = v := by
  let a₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have hdist_nonneg : (0 : ℝ) ≤ dist u v := dist_nonneg
  have hpen_nonneg : (0 : ℝ) ≤ if u a₀ = v a₀ then (0 : ℝ) else 1 := by
    split_ifs <;> norm_num
  have hdist_zero : dist u v = 0 := by
    change dist u v + (if u a₀ = v a₀ then (0 : ℝ) else 1) = 0 at h
    linarith
  exact eq_of_dist_eq_zero hdist_zero

private lemma le_evalDiscreteDist {a b : ℝ} (hab : a ≤ b) (u v : Paths a b) :
    dist u v ≤ evalDiscreteDist hab u v := by
  let a₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩
  have hpen : (0 : ℝ) ≤ if u a₀ = v a₀ then (0 : ℝ) else 1 := by
    split_ifs <;> norm_num
  change dist u v ≤ dist u v + if u a₀ = v a₀ then (0 : ℝ) else 1
  linarith

end OMA.Proof_mo_506155

theorem OMA.solution : type_of% @OMA.S_mo_506155.main := by
  intro a b y₀ hab f T k hT hk hlip
  let m : MetricSpace (OMA.S_mo_506155.Paths a b) :=
    { dist := OMA.Proof_mo_506155.evalDiscreteDist hab
      dist_self := OMA.Proof_mo_506155.evalDiscreteDist_self hab
      dist_comm := OMA.Proof_mo_506155.evalDiscreteDist_comm hab
      dist_triangle := OMA.Proof_mo_506155.evalDiscreteDist_triangle hab
      eq_of_dist_eq_zero := OMA.Proof_mo_506155.eq_of_evalDiscreteDist_eq_zero hab }
  let a₀ : Set.Icc a b := ⟨a, Set.left_mem_Icc.mpr hab⟩
  refine ⟨m, ?_, ?_, ?_⟩
  · refine @Metric.complete_of_cauchySeq_tendsto (OMA.S_mo_506155.Paths a b)
      m.toPseudoMetricSpace ?_
    intro u hu
    have hu_ed : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m₁ ≥ N, ∀ m₂ ≥ N,
        OMA.Proof_mo_506155.evalDiscreteDist hab (u m₁) (u m₂) < ε :=
      fun ε hε => (@Metric.cauchySeq_iff (OMA.S_mo_506155.Paths a b) ℕ
        m.toPseudoMetricSpace _ _ u).mp hu ε hε
    have hu_std : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      rcases hu_ed ε hε with ⟨N, hN⟩
      refine ⟨N, fun m₁ hm₁ m₂ hm₂ => ?_⟩
      exact lt_of_le_of_lt
        (OMA.Proof_mo_506155.le_evalDiscreteDist hab (u m₁) (u m₂)) (hN m₁ hm₁ m₂ hm₂)
    rcases cauchySeq_tendsto_of_complete hu_std with ⟨uLim, huLim⟩
    refine ⟨uLim, ?_⟩
    rw [@Metric.tendsto_atTop (OMA.S_mo_506155.Paths a b) ℕ m.toPseudoMetricSpace _ _ u uLim]
    have hu_const : ∃ N₀ : ℕ, ∀ n ≥ N₀, u n a₀ = u N₀ a₀ := by
      rcases hu_ed (1 / 2) (by norm_num) with ⟨N₀, hN₀⟩
      refine ⟨N₀, fun n hn => ?_⟩
      have hlt : OMA.Proof_mo_506155.evalDiscreteDist hab (u n) (u N₀) < 1 / 2 :=
        hN₀ n hn N₀ le_rfl
      change dist (u n) (u N₀) + (if u n a₀ = u N₀ a₀ then (0 : ℝ) else 1) < 1 / 2 at hlt
      by_contra hne
      have hdist_nonneg : (0 : ℝ) ≤ dist (u n) (u N₀) := dist_nonneg
      simp only [hne, ↓reduceIte] at hlt
      linarith
    rcases hu_const with ⟨N₀, hN₀⟩
    have heval_tendsto : Filter.Tendsto (fun n => u n a₀) Filter.atTop (nhds (uLim a₀)) := by
      rw [Metric.tendsto_atTop]
      intro ε hε
      rcases Metric.tendsto_atTop.mp huLim ε hε with ⟨N, hN⟩
      exact ⟨N, fun n hn =>
        lt_of_le_of_lt ((ContinuousMap.dist_le dist_nonneg).mp (le_refl (dist (u n) uLim)) a₀)
          (hN n hn)⟩
    have hconst_tendsto : Filter.Tendsto (fun n => u n a₀) Filter.atTop (nhds (u N₀ a₀)) :=
      tendsto_const_nhds.congr'
        (Filter.eventually_atTop.mpr ⟨N₀, fun n hn => (hN₀ n hn).symm⟩)
    have huLim_a₀ : uLim a₀ = u N₀ a₀ := tendsto_nhds_unique heval_tendsto hconst_tendsto
    intro ε hε
    rcases Metric.tendsto_atTop.mp huLim ε hε with ⟨N₁, hN₁⟩
    refine ⟨max N₀ N₁, fun n hn => ?_⟩
    have hn₀ : N₀ ≤ n := le_of_max_le_left hn
    have hn₁ : N₁ ≤ n := le_of_max_le_right hn
    have ha : u n a₀ = uLim a₀ := (hN₀ n hn₀).trans huLim_a₀.symm
    change dist (u n) uLim + (if u n a₀ = uLim a₀ then (0 : ℝ) else 1) < ε
    simp only [ha, ↓reduceIte, add_zero]
    exact hN₁ n hn₁
  · refine lt_iff_le_not_ge.mpr ⟨?_, ?_⟩
    · rw [TopologicalSpace.le_def]
      intro s hs
      rw [@Metric.isOpen_iff (OMA.S_mo_506155.Paths a b) m.toPseudoMetricSpace]
      intro u hu
      rcases Metric.isOpen_iff.mp hs u hu with ⟨ε, hε, hball⟩
      refine ⟨ε, hε, fun v hv => hball ?_⟩
      exact lt_of_le_of_lt (OMA.Proof_mo_506155.le_evalDiscreteDist hab v u) hv
    · intro hge
      let U : Set (OMA.S_mo_506155.Paths a b) := {u | u a₀ = 0}
      have hU_m : @IsOpen (OMA.S_mo_506155.Paths a b)
          m.toUniformSpace.toTopologicalSpace U := by
        rw [@Metric.isOpen_iff (OMA.S_mo_506155.Paths a b) m.toPseudoMetricSpace]
        intro u hu
        refine ⟨1, one_pos, fun v hv => ?_⟩
        change OMA.Proof_mo_506155.evalDiscreteDist hab v u < 1 at hv
        change dist v u + (if v a₀ = u a₀ then (0 : ℝ) else 1) < 1 at hv
        have hdist_nonneg : (0 : ℝ) ≤ dist v u := dist_nonneg
        by_cases hva : v a₀ = u a₀
        · exact hva.trans hu
        · simp only [hva, ↓reduceIte] at hv
          linarith
      have hU_std : IsOpen U := hge U hU_m
      let c₀ : OMA.S_mo_506155.Paths a b := ContinuousMap.const (Set.Icc a b) 0
      have hc₀ : c₀ ∈ U := rfl
      rcases Metric.isOpen_iff.mp hU_std c₀ hc₀ with ⟨ε, hε, hball⟩
      let c₁ : OMA.S_mo_506155.Paths a b := ContinuousMap.const (Set.Icc a b) (ε / 2)
      have hdist_c : dist c₁ c₀ ≤ ε / 2 :=
        (ContinuousMap.dist_le (by linarith)).mpr fun t => by
          simp [c₁, c₀, abs_of_pos hε]
      have hc₁_ball : c₁ ∈ Metric.ball c₀ ε := lt_of_le_of_lt hdist_c (half_lt_self hε)
      have hc₁_U : c₁ ∈ U := hball hc₁_ball
      change ε / 2 = 0 at hc₁_U
      linarith
  · refine ⟨hk, @LipschitzWith.of_dist_le_mul (OMA.S_mo_506155.Paths a b)
      (OMA.S_mo_506155.Paths a b) m.toPseudoMetricSpace m.toPseudoMetricSpace k T ?_⟩
    intro u v
    have hTu : T u a₀ = y₀ := by
      rw [hT u a₀]
      exact OMA.Proof_mo_506155.picard_apply_left f a y₀
        (fun s => u (Set.projIcc a b hab s))
    have hTv : T v a₀ = y₀ := by
      rw [hT v a₀]
      exact OMA.Proof_mo_506155.picard_apply_left f a y₀
        (fun s => v (Set.projIcc a b hab s))
    have hTa : T u a₀ = T v a₀ := hTu.trans hTv.symm
    change dist (T u) (T v) + (if T u a₀ = T v a₀ then (0 : ℝ) else 1) ≤
      (k : ℝ) * (dist u v + (if u a₀ = v a₀ then (0 : ℝ) else 1))
    simp only [hTa, ↓reduceIte, add_zero]
    have hpen : (0 : ℝ) ≤ if u a₀ = v a₀ then (0 : ℝ) else 1 := by
      split_ifs <;> norm_num
    calc dist (T u) (T v)
        ≤ (k : ℝ) * dist u v := hlip u v
      _ ≤ (k : ℝ) * (dist u v + if u a₀ = v a₀ then (0 : ℝ) else 1) := by
        exact mul_le_mul_of_nonneg_left (by linarith) k.coe_nonneg
