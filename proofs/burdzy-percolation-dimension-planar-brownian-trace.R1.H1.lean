import OMAReductions.R_burdzy_percolation_dimension_planar_brownian_trace_R1
import Mathlib

/-!
# Analytic-Set Universal Measurability for Burdzy's Planar Brownian Percolation Event

Proves `OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1.H1`:
for every probability measure `μ` on `RationalTimes → ℝ × ℝ` and every `n : ℕ`,
the event that `closure (range w)` contains a Jordan arc of Hausdorff dimension
at most `1 + (1/2)^n` is `NullMeasurableSet` with respect to `μ`.

Architecture:
1. `DimHBorel`: Borel measurability of `{γ : C([0, 1], ℝ²) | dimH (range γ) ≤ d}`
   via countable finite rational-ball covers (`goodCover`).
2. `ArcBorel`: Choquet–Lusin universal measurability of `AnalyticSet`s in Polish spaces,
   Borel measurability of injectivity and `range γ ⊆ closure (range w)`, and Suslin
   projection onto `RationalTimes → ℝ × ℝ`.
-/

namespace DimHBorel

open MeasureTheory Set Filter Topology
open scoped NNReal ENNReal

abbrev Plane := ℝ × ℝ
abbrev UnitI := Set.Icc (0 : ℝ) 1
abbrev QBall := ℚ × ℚ × ℚ

def qBallSet (b : QBall) : Set Plane :=
  Metric.ball ((b.1 : ℝ), (b.2.1 : ℝ)) (b.2.2 : ℝ)

def coverOpen (F : Finset QBall) : Set Plane :=
  ⋃ b ∈ F, qBallSet b

lemma isOpen_coverOpen (F : Finset QBall) : IsOpen (coverOpen F) :=
  isOpen_biUnion fun _ _ => Metric.isOpen_ball

def goodCover (r : ℝ) (m : ℕ) (F : Finset QBall) : Prop :=
  (∀ b ∈ F, 0 < (b.2.2 : ℝ) ∧ (b.2.2 : ℝ) < 1 / ((m : ℝ) + 1)) ∧
  ∑ b ∈ F, (2 * (b.2.2 : ℝ)) ^ r < 1 / ((m : ℝ) + 1)

/-- For any open set `U ⊆ Plane`, the set `{γ : C(UnitI, Plane) | range γ ⊆ U}` is open. -/
lemma isOpen_range_subset {U : Set Plane} (hU : IsOpen U) :
    IsOpen {γ : C(UnitI, Plane) | Set.range γ ⊆ U} := by
  rw [Metric.isOpen_iff]
  intro γ₀ hγ₀
  have hcomp : IsCompact (Set.range γ₀) := isCompact_range γ₀.continuous
  obtain ⟨ε, hε, hthick⟩ := hcomp.exists_thickening_subset_open hU hγ₀
  refine ⟨ε, hε, fun γ hγ => ?_⟩
  rintro _ ⟨t, rfl⟩
  apply hthick
  rw [Metric.mem_thickening_iff]
  refine ⟨γ₀ t, mem_range_self t, ?_⟩
  have hdist : dist (γ t) (γ₀ t) ≤ dist γ γ₀ := ContinuousMap.dist_apply_le_dist t
  exact lt_of_le_of_lt hdist hγ

/-- Elementary `r`-th power sum inequality: `(a + b) ^ r ≤ 2 ^ r * (a ^ r + b ^ r)` for `a, b ≥ 0, r > 0`. -/
lemma rpow_add_le_two_rpow {a b r : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hr : 0 < r) :
    (a + b) ^ r ≤ (2 : ℝ) ^ r * (a ^ r + b ^ r) := by
  have hle : a + b ≤ 2 * max a b := by linarith [le_max_left a b, le_max_right a b]
  have h1 : (a + b) ^ r ≤ (2 * max a b) ^ r :=
    Real.rpow_le_rpow (by linarith) hle hr.le
  rw [Real.mul_rpow (by norm_num) (le_trans ha (le_max_left a b))] at h1
  have hmax : (max a b) ^ r ≤ a ^ r + b ^ r := by
    rcases le_total a b with h | h
    · rw [max_eq_right h]; linarith [Real.rpow_nonneg ha r]
    · rw [max_eq_left h]; linarith [Real.rpow_nonneg hb r]
  exact h1.trans (mul_le_mul_of_nonneg_left hmax (Real.rpow_nonneg (by norm_num) r))

/-- Diameter of a `qBallSet` is at most `2 * ρ`. -/
lemma ediam_qBallSet_le (b : QBall) :
    Metric.ediam (qBallSet b) ≤ ENNReal.ofReal (2 * (b.2.2 : ℝ)) := by
  calc Metric.ediam (Metric.ball ((b.1 : ℝ), (b.2.1 : ℝ)) (b.2.2 : ℝ))
      = Metric.ediam (Metric.eball ((b.1 : ℝ), (b.2.1 : ℝ)) (ENNReal.ofReal (b.2.2 : ℝ))) := by
          rw [Metric.eball_ofReal]
    _ ≤ 2 * ENNReal.ofReal (b.2.2 : ℝ) := Metric.ediam_eball_le
    _ = ENNReal.ofReal (2 * (b.2.2 : ℝ)) := by
        rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]

/-- For `r > 0`, `⨆ (_ : s.Nonempty), (Metric.ediam s) ^ r = (Metric.ediam s) ^ r`. -/
lemma iSup_nonempty_ediam_rpow {s : Set Plane} {r : ℝ} (hr : 0 < r) :
    (⨆ (_ : s.Nonempty), Metric.ediam s ^ r) = Metric.ediam s ^ r := by
  by_cases h : s.Nonempty
  · simp [h]
  · have hs : s = ∅ := Set.not_nonempty_iff_eq_empty.mp h
    simp [hs, ENNReal.zero_rpow_of_pos hr]

/-- Characterization of `μH[r] K = 0` for compact `K ⊆ Plane` and `0 < r` via finite rational-ball covers. -/
lemma hausdorffMeasure_eq_zero_iff_finset_qBall {K : Set Plane} (hK : IsCompact K)
    {r : ℝ} (hr : 0 < r) :
    μH[r] K = 0 ↔ ∀ m : ℕ, ∃ F : Finset QBall, goodCover r m F ∧ K ⊆ coverOpen F := by
  constructor
  · intro hμ m
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    let δ : ℝ≥0∞ := ENNReal.ofReal (1 / (4 * ((m : ℝ) + 1)))
    have hδ_pos : 0 < δ := ENNReal.ofReal_pos.mpr (by positivity)
    let c4 : ℝ := (4 : ℝ) ^ r
    have hc4_pos : 0 < c4 := Real.rpow_pos_of_pos (by norm_num) r
    let tol : ℝ := 1 / (2 * c4 * ((m : ℝ) + 1))
    have htol_pos : 0 < tol := by positivity
    have hinf0 : (⨅ (t : ℕ → Set Plane) (_ : K ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ δ),
        ∑' n, (Metric.ediam (t n)) ^ r) = 0 := by
      have hle : (⨅ (t : ℕ → Set Plane) (_ : K ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ δ),
          ∑' n, (Metric.ediam (t n)) ^ r) ≤ μH[r] K := by
        rw [Measure.hausdorffMeasure_apply]
        refine le_iSup₂_of_le δ hδ_pos ?_
        apply le_of_eq
        congr 1; ext t; congr 1; ext _; congr 1; ext _
        exact tsum_congr fun n => (iSup_nonempty_ediam_rpow hr).symm
      exact le_antisymm (hle.trans hμ.le) (bot_le)
    have hlt_tol : (⨅ (t : ℕ → Set Plane) (_ : K ⊆ ⋃ n, t n) (_ : ∀ n, Metric.ediam (t n) ≤ δ),
        ∑' n, (Metric.ediam (t n)) ^ r) < ENNReal.ofReal tol := by
      rw [hinf0]; exact ENNReal.ofReal_pos.mpr htol_pos
    simp only [iInf_lt_iff] at hlt_tol
    obtain ⟨t, hcov, hdiam, hsum_lt⟩ := hlt_tol
    have hex_ball : ∀ n : ℕ, (t n).Nonempty →
        ∃ b : QBall,
          t n ⊆ qBallSet b ∧
          0 < (b.2.2 : ℝ) ∧
          (b.2.2 : ℝ) < 1 / ((m : ℝ) + 1) ∧
          (2 * (b.2.2 : ℝ)) ^ r ≤
            c4 * (Metric.ediam (t n)).toReal ^ r + (1 / (4 * ((m : ℝ) + 1))) * (1 / 2 : ℝ) ^ n := by
      intro n ⟨p, hp⟩
      set D := (Metric.ediam (t n)).toReal
      have hD_nonneg : 0 ≤ D := ENNReal.toReal_nonneg
      have hD_le : D ≤ 1 / (4 * ((m : ℝ) + 1)) := by
        have h1 : Metric.ediam (t n) ≤ ENNReal.ofReal (1 / (4 * ((m : ℝ) + 1))) := hdiam n
        have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
        rwa [ENNReal.toReal_ofReal (by positivity)] at h2
      let target : ℝ := (1 / (4 * ((m : ℝ) + 1))) * (1 / 2 : ℝ) ^ n
      have htarget_pos : 0 < target := by positivity
      let η : ℝ := min (1 / (8 * ((m : ℝ) + 1))) ((target / (8 : ℝ) ^ r) ^ (1 / r) / 2)
      have hη_pos : 0 < η := by
        apply lt_min (by positivity)
        have h1 : 0 < target / (8 : ℝ) ^ r := div_pos htarget_pos (Real.rpow_pos_of_pos (by norm_num) r)
        exact div_pos (Real.rpow_pos_of_pos h1 _) (by norm_num)
      have hη_le1 : η ≤ 1 / (8 * ((m : ℝ) + 1)) := min_le_left _ _
      have hη_pow : (8 * η) ^ r ≤ target := by
        have hη2 : η ≤ (target / (8 : ℝ) ^ r) ^ (1 / r) / 2 := min_le_right _ _
        have h8η : 8 * η ≤ 8 * ((target / (8 : ℝ) ^ r) ^ (1 / r)) := by
          have : 0 ≤ (target / (8 : ℝ) ^ r) ^ (1 / r) := Real.rpow_nonneg (by positivity) _
          linarith
        calc (8 * η) ^ r
            ≤ (8 * (target / (8 : ℝ) ^ r) ^ (1 / r)) ^ r :=
              Real.rpow_le_rpow (by linarith) h8η hr.le
          _ = (8 : ℝ) ^ r * ((target / (8 : ℝ) ^ r) ^ (1 / r)) ^ r :=
              Real.mul_rpow (by norm_num) (Real.rpow_nonneg (by positivity) _)
          _ = (8 : ℝ) ^ r * (target / (8 : ℝ) ^ r) := by
              rw [← Real.rpow_mul (by positivity), one_div_mul_cancel hr.ne', Real.rpow_one]
          _ = target := mul_div_cancel₀ target (Real.rpow_pos_of_pos (by norm_num) r).ne'
      obtain ⟨ρ, hρ1, hρ2⟩ := exists_rat_btwn (show D + η < D + 2 * η by linarith)
      obtain ⟨cx, hcx1, hcx2⟩ := exists_rat_btwn (show p.1 - η < p.1 + η by linarith)
      obtain ⟨cy, hcy1, hcy2⟩ := exists_rat_btwn (show p.2 - η < p.2 + η by linarith)
      refine ⟨(cx, cy, ρ), ?_, ?_, ?_, ?_⟩
      · intro y hy
        simp only [qBallSet, Metric.mem_ball]
        have hdy : dist y p ≤ D := by
          have hfin : Metric.ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam n)
          rw [← ENNReal.toReal_ofReal dist_nonneg, ← edist_dist]
          exact ENNReal.toReal_mono hfin (Metric.edist_le_ediam_of_mem hy hp)
        have hdp : dist p ((cx : ℝ), (cy : ℝ)) < η := by
          rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt]
          exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
        calc dist y ((cx : ℝ), (cy : ℝ))
            ≤ dist y p + dist p ((cx : ℝ), (cy : ℝ)) := dist_triangle y p _
          _ < D + η := add_lt_add_of_le_of_lt hdy hdp
          _ < (ρ : ℝ) := hρ1
      · linarith
      · have hquarter : 1 / (4 * ((m : ℝ) + 1)) + 2 * (1 / (8 * ((m : ℝ) + 1))) < 1 / ((m : ℝ) + 1) := by
          have h1 : 1 / (4 * ((m : ℝ) + 1)) + 2 * (1 / (8 * ((m : ℝ) + 1))) = 1 / (2 * ((m : ℝ) + 1)) := by
            field_simp; ring
          have h2 : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
          have h3 : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by
            field_simp; ring
          linarith
        linarith
      · have h2ρ : 2 * (ρ : ℝ) ≤ 2 * D + 4 * η := by linarith
        have h1 : (2 * (ρ : ℝ)) ^ r ≤ (2 * D + 4 * η) ^ r :=
          Real.rpow_le_rpow (by linarith) h2ρ hr.le
        have h2 := rpow_add_le_two_rpow (a := 2 * D) (b := 4 * η) (by linarith) (by linarith) hr
        have h3 : (2 : ℝ) ^ r * ((2 * D) ^ r + (4 * η) ^ r) =
            c4 * D ^ r + (8 * η) ^ r := by
          rw [mul_add, ← Real.mul_rpow (by norm_num) (by linarith),
              ← Real.mul_rpow (by norm_num) (by linarith),
              show (2 : ℝ) * (2 * D) = 4 * D by ring,
              show (2 : ℝ) * (4 * η) = 8 * η by ring,
              Real.mul_rpow (by norm_num) hD_nonneg]
        linarith
    classical
    let b : ℕ → QBall := fun n =>
      if h : (t n).Nonempty then Classical.choose (hex_ball n h) else (0, 0, 1)
    let U : ℕ → Set Plane := fun n => if (t n).Nonempty then qBallSet (b n) else ∅
    have hU_open : ∀ n, IsOpen (U n) := fun n => by
      dsimp only [U]; split_ifs
      · exact Metric.isOpen_ball
      · exact isOpen_empty
    have hK_cov : K ⊆ ⋃ n, U n := by
      intro x hx
      obtain ⟨n, hn⟩ := mem_iUnion.mp (hcov hx)
      exact mem_iUnion.mpr ⟨n, by
        have hne : (t n).Nonempty := ⟨x, hn⟩
        simp only [U, if_pos hne, b, dif_pos hne]
        exact (Classical.choose_spec (hex_ball n hne)).1 hn⟩
    obtain ⟨I, hI⟩ := hK.elim_finite_subcover U hU_open hK_cov
    let I' := I.filter (fun n => (t n).Nonempty)
    refine ⟨I'.image b, ⟨?_, ?_⟩, ?_⟩
    · intro q hq
      obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
      have hne : (t n).Nonempty := (Finset.mem_filter.mp hn).2
      simp only [b, dif_pos hne]
      exact ⟨(Classical.choose_spec (hex_ball n hne)).2.1, (Classical.choose_spec (hex_ball n hne)).2.2.1⟩
    · have hle_img : ∑ q ∈ I'.image b, (2 * (q.2.2 : ℝ)) ^ r ≤
          ∑ n ∈ I', (2 * ((b n).2.2 : ℝ)) ^ r :=
        Finset.sum_image_le_of_nonneg (fun q hq => Real.rpow_nonneg (by
          obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hq
          have hne : (t n).Nonempty := (Finset.mem_filter.mp hn).2
          have := (Classical.choose_spec (hex_ball n hne)).2.1
          simp only [b, dif_pos hne]; linarith) r)
      have hle_split : ∑ n ∈ I', (2 * ((b n).2.2 : ℝ)) ^ r ≤
          c4 * ∑ n ∈ I', (Metric.ediam (t n)).toReal ^ r +
          (1 / (4 * ((m : ℝ) + 1))) * ∑ n ∈ I', (1 / 2 : ℝ) ^ n := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_le_sum
        intro n hn
        have hne : (t n).Nonempty := (Finset.mem_filter.mp hn).2
        simp only [b, dif_pos hne]
        exact (Classical.choose_spec (hex_ball n hne)).2.2.2
      have hsum1 : ∑ n ∈ I', (Metric.ediam (t n)).toReal ^ r < tol := by
        have h1 : (∑ n ∈ I', (Metric.ediam (t n)) ^ r) ≤ ∑' n, (Metric.ediam (t n)) ^ r :=
          ENNReal.sum_le_tsum I'
        have h2 : (∑ n ∈ I', (Metric.ediam (t n)) ^ r) < ENNReal.ofReal tol :=
          lt_of_le_of_lt h1 hsum_lt
        have h3 : (∑ n ∈ I', (Metric.ediam (t n)) ^ r) =
            ENNReal.ofReal (∑ n ∈ I', (Metric.ediam (t n)).toReal ^ r) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun n _ => Real.rpow_nonneg ENNReal.toReal_nonneg r)]
          apply Finset.sum_congr rfl
          intro n _
          have hfin : Metric.ediam (t n) ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top (hdiam n)
          rw [← ENNReal.ofReal_rpow_of_nonneg ENNReal.toReal_nonneg hr.le, ENNReal.ofReal_toReal hfin]
        rw [h3] at h2
        exact (ENNReal.ofReal_lt_ofReal_iff htol_pos).mp h2
      have hsum2 : ∑ n ∈ I', (1 / 2 : ℝ) ^ n ≤ 2 := by
        have hsumm : Summable (fun n : ℕ => (1 / 2 : ℝ) ^ n) :=
          summable_geometric_of_lt_one (by norm_num) (by norm_num)
        calc ∑ n ∈ I', (1 / 2 : ℝ) ^ n
            ≤ ∑' n : ℕ, (1 / 2 : ℝ) ^ n :=
              hsumm.sum_le_tsum I' (fun n _ => by positivity)
          _ = 2 := by rw [tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; norm_num
      have hc4_tol : c4 * tol = 1 / (2 * ((m : ℝ) + 1)) := by
        simp only [tol]; field_simp
      have hbound1 : c4 * ∑ n ∈ I', (Metric.ediam (t n)).toReal ^ r < 1 / (2 * ((m : ℝ) + 1)) := by
        rw [← hc4_tol]; exact mul_lt_mul_of_pos_left hsum1 hc4_pos
      have hbound2 : (1 / (4 * ((m : ℝ) + 1))) * ∑ n ∈ I', (1 / 2 : ℝ) ^ n ≤ 1 / (2 * ((m : ℝ) + 1)) := by
        have h1 := mul_le_mul_of_nonneg_left hsum2 (by positivity : (0 : ℝ) ≤ 1 / (4 * ((m : ℝ) + 1)))
        have h2 : 1 / (4 * ((m : ℝ) + 1)) * 2 = 1 / (2 * ((m : ℝ) + 1)) := by field_simp; ring
        linarith
      have hhalf : 1 / (2 * ((m : ℝ) + 1)) + 1 / (2 * ((m : ℝ) + 1)) = 1 / ((m : ℝ) + 1) := by field_simp; ring
      linarith
    · intro x hx
      obtain ⟨n, hn, hxn⟩ := mem_iUnion₂.mp (hI hx)
      by_cases hne : (t n).Nonempty
      · simp only [U, if_pos hne] at hxn
        exact mem_iUnion₂.mpr ⟨b n, Finset.mem_image_of_mem b (Finset.mem_filter.mpr ⟨hn, hne⟩), hxn⟩
      · simp [U, if_neg hne] at hxn
  · intro hcov_all
    rw [← le_zero_iff]
    refine ENNReal.le_of_forall_pos_le_add fun η hη _ => ?_
    rw [zero_add, Measure.hausdorffMeasure_apply]
    refine iSup₂_le fun ε hε => ?_
    have hε_pos : 0 < min ε (η : ℝ≥0∞) := lt_min hε (ENNReal.coe_pos.mpr hη)
    obtain ⟨δ, hδ_pos, hδ_le⟩ : ∃ δ : ℝ, 0 < δ ∧ ENNReal.ofReal δ ≤ min ε (η : ℝ≥0∞) := by
      rcases eq_or_ne (min ε (η : ℝ≥0∞)) ⊤ with htop | hne
      · exact ⟨1, one_pos, by rw [htop]; exact le_top⟩
      · refine ⟨(min ε (η : ℝ≥0∞)).toReal, ENNReal.toReal_pos hε_pos.ne' hne, ?_⟩
        rw [ENNReal.ofReal_toReal hne]
    obtain ⟨m, hm⟩ := exists_nat_gt (2 / δ)
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have h2m_le : 2 / ((m : ℝ) + 1) ≤ δ := by
      rw [div_le_iff₀ hm_pos]
      have h1 : 2 / δ < (m : ℝ) + 1 := by linarith
      rw [div_lt_iff₀ hδ_pos] at h1
      linarith
    have h1m_le : 1 / ((m : ℝ) + 1) ≤ δ := by
      have hpos1 : (0 : ℝ) < 1 / ((m : ℝ) + 1) := by positivity
      have h2eq : 2 / ((m : ℝ) + 1) = 1 / ((m : ℝ) + 1) + 1 / ((m : ℝ) + 1) := by field_simp; ring
      linarith
    obtain ⟨F, ⟨hF_rad, hF_sum⟩, hF_cov⟩ := hcov_all m
    let e : F ≃ Fin F.card := F.equivFin
    let t : ℕ → Set Plane := fun n => if h : n < F.card then qBallSet (e.symm ⟨n, h⟩).1 else ∅
    have ht_cov : K ⊆ ⋃ n, t n := by
      intro x hx
      obtain ⟨b, hbF, hxb⟩ := mem_iUnion₂.mp (hF_cov hx)
      let i := e ⟨b, hbF⟩
      exact mem_iUnion.mpr ⟨i.1, by simp [t, dif_pos i.2, i, hxb]⟩
    have ht_diam : ∀ n, Metric.ediam (t n) ≤ ε := by
      intro n
      dsimp only [t]
      split_ifs with h
      · have hrad := hF_rad (e.symm ⟨n, h⟩).1 (e.symm ⟨n, h⟩).2
        have h2mul : 2 * ((e.symm ⟨n, h⟩).1.2.2 : ℝ) ≤ 2 / ((m : ℝ) + 1) := by
          have := hrad.2
          have h2eq : 2 * (1 / ((m : ℝ) + 1)) = 2 / ((m : ℝ) + 1) := by ring
          linarith
        calc Metric.ediam (qBallSet (e.symm ⟨n, h⟩).1)
            ≤ ENNReal.ofReal (2 * ((e.symm ⟨n, h⟩).1.2.2 : ℝ)) := ediam_qBallSet_le _
          _ ≤ ENNReal.ofReal (2 / ((m : ℝ) + 1)) := ENNReal.ofReal_le_ofReal h2mul
          _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal h2m_le
          _ ≤ min ε (η : ℝ≥0∞) := hδ_le
          _ ≤ ε := min_le_left _ _
      · simp
    refine iInf_le_of_le t (iInf_le_of_le ht_cov (iInf_le_of_le ht_diam ?_))
    have htsum_eq : (∑' n, ⨆ (_ : (t n).Nonempty), Metric.ediam (t n) ^ r) =
        ∑ i : Fin F.card, (Metric.ediam (qBallSet (e.symm i).1)) ^ r := by
      rw [tsum_congr fun n => iSup_nonempty_ediam_rpow hr]
      rw [tsum_eq_sum (s := Finset.range F.card) (fun n hn => by
        have hge : ¬ n < F.card := by simpa using hn
        simp [t, dif_neg hge, ENNReal.zero_rpow_of_pos hr])]
      rw [← Fin.sum_univ_eq_sum_range (fun n => Metric.ediam (t n) ^ r)]
      apply Finset.sum_congr rfl
      intro i _
      simp [t, dif_pos i.2]
    rw [htsum_eq]
    calc ∑ i : Fin F.card, (Metric.ediam (qBallSet (e.symm i).1)) ^ r
        ≤ ∑ i : Fin F.card, ENNReal.ofReal ((2 * ((e.symm i).1.2.2 : ℝ)) ^ r) := by
          apply Finset.sum_le_sum
          intro i _
          have hrad := hF_rad (e.symm i).1 (e.symm i).2
          calc (Metric.ediam (qBallSet (e.symm i).1)) ^ r
              ≤ (ENNReal.ofReal (2 * ((e.symm i).1.2.2 : ℝ))) ^ r :=
                ENNReal.rpow_le_rpow (ediam_qBallSet_le _) hr.le
            _ = ENNReal.ofReal ((2 * ((e.symm i).1.2.2 : ℝ)) ^ r) :=
                ENNReal.ofReal_rpow_of_nonneg (by linarith [hrad.1]) hr.le
      _ = ENNReal.ofReal (∑ b ∈ F, (2 * (b.2.2 : ℝ)) ^ r) := by
          rw [ENNReal.ofReal_sum_of_nonneg (fun b hb => Real.rpow_nonneg (by linarith [(hF_rad b hb).1]) r)]
          rw [← Finset.sum_coe_sort F (fun b => ENNReal.ofReal ((2 * (b.2.2 : ℝ)) ^ r))]
          exact Fintype.sum_equiv e.symm _ _ (fun _ => rfl)
      _ ≤ ENNReal.ofReal (1 / ((m : ℝ) + 1)) := ENNReal.ofReal_le_ofReal hF_sum.le
      _ ≤ ENNReal.ofReal δ := ENNReal.ofReal_le_ofReal h1m_le
      _ ≤ min ε (η : ℝ≥0∞) := hδ_le
      _ ≤ (η : ℝ≥0∞) := min_le_right _ _

/-- **Main Theorem of Part 1:** For any `d : ℝ≥0∞`, `{γ : C(UnitI, Plane) | dimH (range γ) ≤ d}`
is a Borel (`MeasurableSet`) subset of `C(UnitI, Plane)`. -/
theorem measurableSet_dimH_le [MeasurableSpace C(UnitI, Plane)] [BorelSpace C(UnitI, Plane)]
    (d : ℝ≥0∞) :
    MeasurableSet {γ : C(UnitI, Plane) | dimH (Set.range γ) ≤ d} := by
  by_cases hd_top : d = ⊤
  · subst hd_top
    have : {γ : C(UnitI, Plane) | dimH (Set.range γ) ≤ ⊤} = Set.univ := by ext γ; simp
    rw [this]; exact MeasurableSet.univ
  have hchar : {γ : C(UnitI, Plane) | dimH (Set.range γ) ≤ d} =
      ⋂ (r : ℚ) (_ : d < ENNReal.ofReal (r : ℝ)),
      ⋂ (m : ℕ),
      ⋃ (F : Finset QBall) (_ : goodCover (r : ℝ) m F),
        {γ : C(UnitI, Plane) | Set.range γ ⊆ coverOpen F} := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    have hcomp : IsCompact (Set.range γ) := isCompact_range γ.continuous
    constructor
    · intro hdim r hr_gt m
      have hr_pos : 0 < (r : ℝ) := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hr_gt)
      let rq : ℝ≥0 := ⟨(r : ℝ), hr_pos.le⟩
      have hμ0 : μH[(rq : ℝ)] (Set.range γ) = 0 := by
        have hrq_eq : (rq : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) :=
          (ENNReal.ofReal_eq_coe_nnreal hr_pos.le).symm
        exact hausdorffMeasure_of_dimH_lt (d := rq) (hrq_eq ▸ lt_of_le_of_lt hdim hr_gt)
      obtain ⟨F, hF1, hF2⟩ := (hausdorffMeasure_eq_zero_iff_finset_qBall hcomp hr_pos).mp hμ0 m
      exact ⟨F, hF1, hF2⟩
    · intro hall
      refine le_of_forall_gt_imp_ge_of_dense fun s hs => ?_
      have hd_eq : d = ENNReal.ofReal d.toReal := (ENNReal.ofReal_toReal hd_top).symm
      obtain ⟨r, hr1, hr2⟩ : ∃ r : ℚ, d < ENNReal.ofReal (r : ℝ) ∧ ENNReal.ofReal (r : ℝ) ≤ s := by
        rcases eq_or_ne s ⊤ with rfl | hs_ne
        · obtain ⟨r, hr⟩ := exists_rat_gt d.toReal
          refine ⟨r, ?_, le_top⟩
          rw [hd_eq]
          exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hr)).mpr hr
        · have hlt_real : d.toReal < s.toReal :=
            (ENNReal.toReal_lt_toReal hd_top hs_ne).mpr hs
          obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn hlt_real
          refine ⟨r, ?_, ?_⟩
          · rw [hd_eq]
            exact (ENNReal.ofReal_lt_ofReal_iff (lt_of_le_of_lt ENNReal.toReal_nonneg hr1)).mpr hr1
          · rw [← ENNReal.ofReal_toReal hs_ne]
            exact ENNReal.ofReal_le_ofReal hr2.le
      have hr_pos : 0 < (r : ℝ) := ENNReal.ofReal_pos.mp (lt_of_le_of_lt bot_le hr1)
      let rq : ℝ≥0 := ⟨(r : ℝ), hr_pos.le⟩
      have hμ0 : μH[(rq : ℝ)] (Set.range γ) = 0 :=
        (hausdorffMeasure_eq_zero_iff_finset_qBall hcomp hr_pos).mpr
          (fun m => let ⟨F, hF1, hF2⟩ := hall r hr1 m; ⟨F, hF1, hF2⟩)
      have hle_r : dimH (Set.range γ) ≤ (rq : ℝ≥0∞) :=
        dimH_le_of_hausdorffMeasure_ne_top (d := rq) (by rw [hμ0]; exact ENNReal.zero_ne_top)
      have hrq_eq : (rq : ℝ≥0∞) = ENNReal.ofReal (r : ℝ) := (ENNReal.ofReal_eq_coe_nnreal hr_pos.le).symm
      exact (hrq_eq ▸ hle_r).trans hr2
  rw [hchar]
  exact MeasurableSet.iInter fun r => MeasurableSet.iInter fun _ =>
    MeasurableSet.iInter fun m => MeasurableSet.iUnion fun F =>
      MeasurableSet.iUnion fun _ => (isOpen_range_subset (isOpen_coverOpen F)).measurableSet

end DimHBorel

namespace ArcBorel

open MeasureTheory Set Topology Filter
open scoped NNReal ENNReal

abbrev UnitI := Set.Icc (0 : ℝ) 1
abbrev Plane := ℝ × ℝ
abbrev RatTimes := Set.Icc (0 : ℚ≥0) 1
abbrev RatUnitI := Set.Icc (0 : ℚ) 1

/-- Coercion from `RatUnitI` (`ℚ ∩ [0, 1]`) to `UnitI` (`ℝ ∩ [0, 1]`). -/
def qToUnitI (q : RatUnitI) : UnitI :=
  ⟨(q.1 : ℝ), ⟨by exact_mod_cast q.2.1, by exact_mod_cast q.2.2⟩⟩

/-- Density of `qToUnitI` in `UnitI`: every `u ∈ [0, 1]` is within `ε > 0` of some `qToUnitI q`. -/
lemma exists_ratUnitI_dist_lt (u : UnitI) {ε : ℝ} (hε : 0 < ε) :
    ∃ q : RatUnitI, dist (qToUnitI q) u < ε := by
  by_cases hu0 : u.1 = 0
  · refine ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    simp only [qToUnitI, Rat.cast_zero, hu0, sub_zero, abs_zero]
    exact hε
  · have hu_pos : 0 < u.1 := lt_of_le_of_ne u.2.1 (Ne.symm hu0)
    have hlt : max 0 (u.1 - ε / 2) < u.1 := max_lt hu_pos (by linarith)
    obtain ⟨q, hq1, hq2⟩ := exists_rat_btwn hlt
    have hq_nonneg : (0 : ℚ) ≤ q := by exact_mod_cast (le_max_left 0 (u.1 - ε / 2)).trans hq1.le
    have hq_le1 : q ≤ 1 := by exact_mod_cast hq2.le.trans u.2.2
    refine ⟨⟨q, ⟨hq_nonneg, hq_le1⟩⟩, ?_⟩
    rw [Subtype.dist_eq, Real.dist_eq]
    change |(q : ℝ) - u.1| < ε
    have hq_gt : u.1 - ε / 2 < (q : ℝ) := lt_of_le_of_lt (le_max_right _ _) hq1
    rw [abs_lt]
    constructor <;> linarith

/-! ### Part 1: Choquet–Lusin Universal Measurability of Analytic Sets -/

/-- **Lusin–Choquet Theorem:** Every analytic set in a Polish space is null-measurable with
    respect to every finite Borel measure. -/
theorem analyticSet_nullMeasurableSet {α : Type*} [TopologicalSpace α] [PolishSpace α]
    [MeasurableSpace α] [BorelSpace α] (μ : Measure α) [IsFiniteMeasure μ]
    {s : Set α} (hs : AnalyticSet s) : NullMeasurableSet s μ := by
  let _ : MetricSpace α := TopologicalSpace.metrizableSpaceMetric α
  by_cases h0 : μ s = 0
  · exact NullMeasurableSet.of_null h0
  have hne : s.Nonempty := by
    by_contra h
    rw [Set.not_nonempty_iff_eq_empty] at h
    rw [h, measure_empty] at h0
    exact h0 rfl
  -- From `AnalyticSet s` and `s.Nonempty`, get continuous `f : (ℕ → ℕ) → α` with `range f = s`.
  have hex : ∃ f : (ℕ → ℕ) → α, Continuous f ∧ Set.range f = s := by
    rw [AnalyticSet] at hs
    rcases hs with rfl | h
    · exact absurd rfl hne.ne_empty
    · exact h
  obtain ⟨f, hf, hrange⟩ := hex
  -- Key Choquet inner approximation: for any `c < μ s`, there is a compact `K ⊆ s` with `c ≤ μ K`.
  have hinner : ∀ c : ℝ≥0∞, c < μ s → ∃ K : Set α, IsCompact K ∧ K ⊆ s ∧ c ≤ μ K := by
    intro c hc
    -- Define the finite-prefix tube `tube N k = {x : ℕ → ℕ | ∀ j < k, x j ≤ N j}`.
    let tube (p : List ℕ) : Set (ℕ → ℕ) :=
      {x : ℕ → ℕ | ∀ j (hj : j < p.length), x j ≤ p.get ⟨j, hj⟩}
    -- Inductively build `P : ℕ → List ℕ` with `(P k).length = k`, `P (k+1) = P k ++ [n_k]`,
    -- and `c < μ (f '' tube (P k))`!
    have hstep : ∀ (p : List ℕ), c < μ (f '' tube p) →
        ∃ m : ℕ, c < μ (f '' tube (p ++ [m])) := by
      intro p hp
      have hmono : Monotone (fun m : ℕ => f '' tube (p ++ [m])) := by
        intro m₁ m₂ hm
        refine Set.image_mono fun x hx j hj => ?_
        simp only [List.length_append, List.length_singleton] at hj
        by_cases hjp : j < p.length
        · have h1 := hx j (by simp; omega)
          simp only [List.get_eq_getElem, List.getElem_append_left hjp] at h1 ⊢
          exact h1
        · have hjeq : j = p.length := by omega
          subst hjeq
          have h1 := hx p.length (by simp)
          simp only [List.get_eq_getElem, List.getElem_append_right le_rfl, Nat.sub_self,
            List.getElem_singleton] at h1 ⊢
          exact h1.trans hm
      have hunion : (⋃ m : ℕ, f '' tube (p ++ [m])) = f '' tube p := by
        ext y
        simp only [Set.mem_iUnion, Set.mem_image]
        constructor
        · rintro ⟨m, x, hx, rfl⟩
          refine ⟨x, fun j hj => ?_, rfl⟩
          have h1 := hx j (by simp; omega)
          simpa [List.get_eq_getElem, List.getElem_append_left hj] using h1
        · rintro ⟨x, hx, rfl⟩
          refine ⟨x p.length, x, fun j hj => ?_, rfl⟩
          simp only [List.length_append, List.length_singleton] at hj
          by_cases hjp : j < p.length
          · simpa [List.get_eq_getElem, List.getElem_append_left hjp] using hx j hjp
          · have hjeq : j = p.length := by omega
            subst hjeq
            simp [List.get_eq_getElem, List.getElem_append_right le_rfl]
      have hsup : μ (f '' tube p) = ⨆ m : ℕ, μ (f '' tube (p ++ [m])) := by
        rw [← hunion, hmono.measure_iUnion]
      rw [hsup] at hp
      exact lt_iSup_iff.mp hp
    -- Build the sequence `seq : ℕ → {p : List ℕ // c < μ (f '' tube p)}` by recursion!
    have hbase : c < μ (f '' tube []) := by
      have : tube [] = Set.univ := by ext x; simp [tube]
      rw [this, Set.image_univ, hrange]; exact hc
    let seq : ℕ → {p : List ℕ // c < μ (f '' tube p)} :=
      Nat.rec ⟨[], hbase⟩ fun _ prev =>
        let m := Classical.choose (hstep prev.1 prev.2)
        ⟨prev.1 ++ [m], Classical.choose_spec (hstep prev.1 prev.2)⟩
    have hseq_len : ∀ k : ℕ, (seq k).val.length = k := by
      intro k; induction k with
      | zero => rfl
      | succ k ih =>
        change ((seq k).val ++ [Classical.choose (hstep (seq k).val (seq k).property)]).length = k + 1
        rw [List.length_append, List.length_singleton, ih]
    have hseq_prefix : ∀ k j (hj : j < k),
        (seq (k + 1)).val[j]'(by have := hseq_len (k + 1); omega) =
        (seq k).val[j]'(by have := hseq_len k; omega) := by
      intro k j hj
      exact List.getElem_append_left (by rw [hseq_len]; exact hj)
    -- Extract the coordinate bound `N : ℕ → ℕ`!
    let N : ℕ → ℕ := fun j => (seq (j + 1)).val[j]'(by have := hseq_len (j + 1); omega)
    have hseq_get : ∀ k j (hj : j < (seq k).val.length), (seq k).val.get ⟨j, hj⟩ = N j := by
      intro k
      induction k with
      | zero => intro j hj; simp [seq] at hj
      | succ k ih =>
        intro j hj
        have hjk : j < k + 1 := by have := hseq_len (k + 1); omega
        by_cases hlt : j < k
        · change (seq (k + 1)).val[j]'hj = N j
          rw [hseq_prefix k j hlt]
          exact ih j (by rw [hseq_len]; exact hlt)
        · have hjeq : j = k := by omega
          subst hjeq
          rfl
    let C : Set (ℕ → ℕ) := Set.univ.pi fun j => Set.Iic (N j)
    have hC_comp : IsCompact C := isCompact_univ_pi fun j => (Set.finite_le_nat (N j)).isCompact
    refine ⟨f '' C, hC_comp.image hf, ?_, ?_⟩
    · rw [← hrange]; exact Set.image_subset_range f C
    · -- Prove `c ≤ μ (f '' C)` via outer regularity of `μ`!
      rw [Set.measure_eq_iInf_isOpen (f '' C) μ]
      refine le_iInf fun U => le_iInf fun hKU => le_iInf fun hUopen => ?_
      -- For every `x ∈ C`, `f ⁻¹' U` is an open neighborhood of `x`, so pick a finite cylinder!
      have hcyl : ∀ x ∈ C, ∃ M : ℕ, ∀ z : ℕ → ℕ, (∀ j < M, z j = x j) → f z ∈ U := by
        intro x hx
        have hmem : f ⁻¹' U ∈ 𝓝 x := (hUopen.preimage hf).mem_nhds (hKU ⟨x, hx, rfl⟩)
        rw [nhds_pi, Filter.mem_pi'] at hmem
        rcases hmem with ⟨I, t, ht, hsub⟩
        refine ⟨I.sup id + 1, fun z hz => ?_⟩
        apply hsub
        intro j hj
        have hlt : j < I.sup id + 1 := Nat.lt_succ_of_le (Finset.le_sup (f := id) hj)
        rw [hz j hlt]
        exact mem_of_mem_nhds (ht j)
      choose M hM using hcyl
      let cyl (x : C) : Set (ℕ → ℕ) := {z | ∀ j < M x.1 x.2, z j = x.1 j}
      have hcyl_open : ∀ x : C, IsOpen (cyl x) := by
        intro x
        have heq : cyl x = ⋂ j : Fin (M x.1 x.2), (fun z : ℕ → ℕ => z j.1) ⁻¹' {x.1 j.1} := by
          ext z; simp [cyl, Fin.forall_iff]
        rw [heq]
        exact isOpen_iInter_of_finite fun j => isOpen_discrete _ |>.preimage (continuous_apply j.1)
      have hcov : C ⊆ ⋃ x : C, cyl x := fun x hx =>
        Set.mem_iUnion.mpr ⟨⟨x, hx⟩, fun _ _ => rfl⟩
      obtain ⟨G, hG⟩ := hC_comp.elim_finite_subcover cyl hcyl_open hcov
      let Mmax : ℕ := G.sup fun x => M x.1 x.2
      have htube_sub : f '' tube (seq Mmax).1 ⊆ U := by
        rintro _ ⟨z, hz, rfl⟩
        let z' : ℕ → ℕ := fun j => if j < Mmax then z j else 0
        have hz'C : z' ∈ C := by
          intro j _
          dsimp only [z']
          split_ifs with hj
          · have h1 := hz j (by rw [hseq_len]; exact hj)
            rwa [hseq_get] at h1
          · exact Nat.zero_le _
        have hz'cov := hG hz'C
        simp only [Set.mem_iUnion] at hz'cov
        rcases hz'cov with ⟨x, hxG, hzx⟩
        apply hM x.1 x.2 z
        intro j hj
        have hjm : j < Mmax := lt_of_lt_of_le hj (Finset.le_sup (f := fun x : C => M x.1 x.2) hxG)
        have h1 := hzx j hj
        simpa [z', hjm] using h1
      exact (seq Mmax).2.le.trans (measure_mono htube_sub)
  -- Take a sequence of compacts `K n ⊆ s` with `μ s - 1/(n+1) ≤ μ (K n)`, and union them!
  have hfin : μ s ≠ ⊤ := measure_ne_top μ s
  have hcomp_seq : ∀ n : ℕ, ∃ K : Set α, IsCompact K ∧ K ⊆ s ∧
      μ s ≤ μ K + (1 : ℝ≥0∞) / (n + 1 : ℕ) := by
    intro n
    have hpos : (0 : ℝ≥0∞) < (1 : ℝ≥0∞) / (n + 1 : ℕ) := by
      rw [one_div]; exact ENNReal.inv_pos.mpr (ENNReal.natCast_ne_top _)
    by_cases hle : μ s ≤ (1 : ℝ≥0∞) / (n + 1 : ℕ)
    · refine ⟨∅, isCompact_empty, Set.empty_subset _, ?_⟩
      rw [measure_empty, zero_add]; exact hle
    · have hlt : μ s - (1 : ℝ≥0∞) / (n + 1 : ℕ) < μ s :=
        ENNReal.sub_lt_self hfin h0 hpos.ne'
      obtain ⟨K, hKc, hKs, hKμ⟩ := hinner _ hlt
      refine ⟨K, hKc, hKs, ?_⟩
      calc μ s = (μ s - (1 : ℝ≥0∞) / (n + 1 : ℕ)) + (1 : ℝ≥0∞) / (n + 1 : ℕ) :=
            (tsub_add_cancel_of_le (le_of_not_ge hle)).symm
        _ ≤ μ K + (1 : ℝ≥0∞) / (n + 1 : ℕ) := by gcongr
  choose K hKc hKs hKμ using hcomp_seq
  let B : Set α := ⋃ n : ℕ, K n
  have hBm : MeasurableSet B := MeasurableSet.iUnion fun n => (hKc n).isClosed.measurableSet
  have hBs : B ⊆ s := Set.iUnion_subset hKs
  have hμB_ge : μ s ≤ μ B := by
    have hle : ∀ n : ℕ, μ s ≤ μ B + (1 : ℝ≥0∞) / (n + 1 : ℕ) := fun n =>
      (hKμ n).trans (by gcongr; exact Set.subset_iUnion K n)
    have htend : Tendsto (fun n : ℕ => μ B + (1 : ℝ≥0∞) / (n + 1 : ℕ)) atTop (𝓝 (μ B + 0)) := by
      refine tendsto_const_nhds.add ?_
      have h1 : Tendsto (fun n : ℕ => ((n + 1 : ℕ) : ℝ≥0∞)⁻¹) atTop (𝓝 0) :=
        ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1)
      simpa only [one_div] using h1
    rw [add_zero] at htend
    exact ge_of_tendsto htend (Eventually.of_forall hle)
  have hμ_diff : μ (toMeasurable μ s \ B) = 0 := by
    have hsub : B ⊆ toMeasurable μ s := hBs.trans (subset_toMeasurable μ s)
    rw [measure_sdiff hsub hBm.nullMeasurableSet (measure_ne_top μ B), measure_toMeasurable]
    exact tsub_eq_zero_of_le hμB_ge
  have hae : s =ᵐ[μ] B := by
    rw [ae_eq_set]
    exact ⟨measure_mono_null (Set.sdiff_subset_sdiff_left (subset_toMeasurable μ s)) hμ_diff,
      by rw [Set.sdiff_eq_empty.mpr hBs, measure_empty]⟩
  exact hBm.nullMeasurableSet.congr hae.symm

/-! ### Part 2: Borel Measurability of Injectivity & Range-in-Closure -/

/-- The set of injective continuous curves `γ : [0, 1] → ℝ²` is Borel measurable in `C([0, 1], ℝ²)`. -/
theorem measurableSet_injective [MeasurableSpace C(UnitI, Plane)] [BorelSpace C(UnitI, Plane)] :
    MeasurableSet {γ : C(UnitI, Plane) | Function.Injective γ} := by
  have heq : {γ : C(UnitI, Plane) | Function.Injective γ} =
      ⋂ m : ℕ, ⋃ k : ℕ, ⋂ (q₁ : RatUnitI) (q₂ : RatUnitI)
        (_ : (1 : ℝ) / ((m : ℝ) + 1) ≤ |(q₁.1 : ℝ) - (q₂.1 : ℝ)|),
        {γ : C(UnitI, Plane) | (1 : ℝ) / ((k : ℝ) + 1) ≤ dist (γ (qToUnitI q₁)) (γ (qToUnitI q₂))} := by
    ext γ
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hinj m
      let D : Set (UnitI × UnitI) := {p | (1 : ℝ) / ((m : ℝ) + 1) ≤ |p.1.1 - p.2.1|}
      have hD_closed : IsClosed D :=
        isClosed_le continuous_const
          (((continuous_subtype_val.comp continuous_fst).sub
            (continuous_subtype_val.comp continuous_snd)).abs)
      have hD_comp : IsCompact D := hD_closed.isCompact
      by_cases hDne : D.Nonempty
      · have hdist_cont : Continuous (fun p : UnitI × UnitI => dist (γ p.1) (γ p.2)) :=
          (γ.continuous.comp continuous_fst).dist (γ.continuous.comp continuous_snd)
        obtain ⟨p₀, hp₀D, hp₀min⟩ := hD_comp.exists_isMinOn hDne hdist_cont.continuousOn
        have hp₀_ne : p₀.1 ≠ p₀.2 := by
          intro heq
          have h1 : (1 : ℝ) / ((m : ℝ) + 1) ≤ |p₀.1.1 - p₀.2.1| := hp₀D
          rw [heq, sub_self, abs_zero] at h1
          have hpos : (0 : ℝ) < (1 : ℝ) / ((m : ℝ) + 1) := by positivity
          linarith
        have hδ_pos : 0 < dist (γ p₀.1) (γ p₀.2) :=
          dist_pos.mpr (fun h => hp₀_ne (hinj h))
        obtain ⟨k, hk⟩ := exists_nat_one_div_lt hδ_pos
        refine ⟨k, fun q₁ q₂ hq => ?_⟩
        have hmem : (qToUnitI q₁, qToUnitI q₂) ∈ D := hq
        exact hk.le.trans (hp₀min hmem)
      · refine ⟨0, fun q₁ q₂ hq => ?_⟩
        exact absurd ⟨(qToUnitI q₁, qToUnitI q₂), hq⟩ hDne
    · intro hcond u v huv
      by_contra hne
      have hdiff_pos : 0 < |u.1 - v.1| := abs_pos.mpr (sub_ne_zero.mpr (fun h => hne (Subtype.ext h)))
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < |u.1 - v.1| / 2 by linarith)
      obtain ⟨k, hk⟩ := hcond m
      have hε₁_pos : (0 : ℝ) < 1 / (2 * ((m : ℝ) + 1)) := by positivity
      have hε₂_pos : (0 : ℝ) < 1 / (3 * ((k : ℝ) + 1)) := by positivity
      obtain ⟨δu, hδu_pos, hδu⟩ := Metric.continuousAt_iff.mp (γ.continuous.continuousAt (x := u)) _ hε₂_pos
      obtain ⟨δv, hδv_pos, hδv⟩ := Metric.continuousAt_iff.mp (γ.continuous.continuousAt (x := v)) _ hε₂_pos
      obtain ⟨q₁, hq₁⟩ := exists_ratUnitI_dist_lt u (lt_min hε₁_pos hδu_pos)
      obtain ⟨q₂, hq₂⟩ := exists_ratUnitI_dist_lt v (lt_min hε₁_pos hδv_pos)
      have hq₁_u : |(q₁.1 : ℝ) - u.1| < 1 / (2 * ((m : ℝ) + 1)) := by
        have h := lt_of_lt_of_le hq₁ (min_le_left _ _)
        rwa [Subtype.dist_eq, Real.dist_eq] at h
      have hq₂_v : |(q₂.1 : ℝ) - v.1| < 1 / (2 * ((m : ℝ) + 1)) := by
        have h := lt_of_lt_of_le hq₂ (min_le_left _ _)
        rwa [Subtype.dist_eq, Real.dist_eq] at h
      have hq_sep : (1 : ℝ) / ((m : ℝ) + 1) ≤ |(q₁.1 : ℝ) - (q₂.1 : ℝ)| := by
        have htri : |u.1 - v.1| ≤ |(q₁.1 : ℝ) - u.1| + |(q₁.1 : ℝ) - (q₂.1 : ℝ)| + |(q₂.1 : ℝ) - v.1| := by
          have h1 : u.1 - v.1 = -((q₁.1 : ℝ) - u.1) + ((q₁.1 : ℝ) - (q₂.1 : ℝ)) + ((q₂.1 : ℝ) - v.1) := by ring
          rw [h1]
          calc |-((q₁.1 : ℝ) - u.1) + ((q₁.1 : ℝ) - (q₂.1 : ℝ)) + ((q₂.1 : ℝ) - v.1)|
              ≤ |-((q₁.1 : ℝ) - u.1) + ((q₁.1 : ℝ) - (q₂.1 : ℝ))| + |(q₂.1 : ℝ) - v.1| := abs_add_le _ _
            _ ≤ (|-((q₁.1 : ℝ) - u.1)| + |(q₁.1 : ℝ) - (q₂.1 : ℝ)|) + |(q₂.1 : ℝ) - v.1| := by
                gcongr; exact abs_add_le _ _
            _ = |(q₁.1 : ℝ) - u.1| + |(q₁.1 : ℝ) - (q₂.1 : ℝ)| + |(q₂.1 : ℝ) - v.1| := by rw [abs_neg]
        have h2 : (1 : ℝ) / ((m : ℝ) + 1) + (1 : ℝ) / (2 * ((m : ℝ) + 1)) + (1 : ℝ) / (2 * ((m : ℝ) + 1)) =
            2 * ((1 : ℝ) / ((m : ℝ) + 1)) := by
          have hpos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
          field_simp; ring
        linarith
      have hdist_ge := hk q₁ q₂ hq_sep
      have hd₁ : dist (γ (qToUnitI q₁)) (γ u) < 1 / (3 * ((k : ℝ) + 1)) :=
        hδu (lt_of_lt_of_le hq₁ (min_le_right _ _))
      have hd₂ : dist (γ (qToUnitI q₂)) (γ v) < 1 / (3 * ((k : ℝ) + 1)) :=
        hδv (lt_of_lt_of_le hq₂ (min_le_right _ _))
      have hdist_le : dist (γ (qToUnitI q₁)) (γ (qToUnitI q₂)) ≤
          dist (γ (qToUnitI q₁)) (γ u) + dist (γ (qToUnitI q₂)) (γ v) := by
        rw [← huv, dist_comm (γ (qToUnitI q₂)) (γ u)]
        exact dist_triangle _ _ _
      have h3 : (1 : ℝ) / (3 * ((k : ℝ) + 1)) + (1 : ℝ) / (3 * ((k : ℝ) + 1)) < (1 : ℝ) / ((k : ℝ) + 1) := by
        have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        field_simp
        linarith
      linarith
  rw [heq]
  refine MeasurableSet.iInter fun m => MeasurableSet.iUnion fun k =>
    MeasurableSet.iInter fun q₁ => MeasurableSet.iInter fun q₂ => MeasurableSet.iInter fun _ => ?_
  have hcont : Continuous (fun γ : C(UnitI, Plane) => dist (γ (qToUnitI q₁)) (γ (qToUnitI q₂))) :=
    (continuous_eval_const (qToUnitI q₁)).dist (continuous_eval_const (qToUnitI q₂))
  exact (isClosed_le continuous_const hcont).measurableSet

/-- The set of pairs `(w, γ)` such that `range γ ⊆ closure (range w)` is Borel measurable in
    `(RatTimes → Plane) × C(UnitI, Plane)`. -/
theorem measurableSet_range_subset_closure [MeasurableSpace C(UnitI, Plane)] [BorelSpace C(UnitI, Plane)] :
    MeasurableSet {p : (RatTimes → Plane) × C(UnitI, Plane) | Set.range p.2 ⊆ closure (Set.range p.1)} := by
  have heq : {p : (RatTimes → Plane) × C(UnitI, Plane) | Set.range p.2 ⊆ closure (Set.range p.1)} =
      ⋂ (q : RatUnitI) (m : ℕ), ⋃ t : RatTimes,
        {p : (RatTimes → Plane) × C(UnitI, Plane) | dist (p.2 (qToUnitI q)) (p.1 t) < (1 : ℝ) / ((m : ℝ) + 1)} := by
    ext ⟨w, γ⟩
    simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_iUnion]
    constructor
    · intro hsub q m
      have hmem : γ (qToUnitI q) ∈ closure (Set.range w) := hsub ⟨qToUnitI q, rfl⟩
      rw [Metric.mem_closure_iff] at hmem
      obtain ⟨y, ⟨t, rfl⟩, ht⟩ := hmem ((1 : ℝ) / ((m : ℝ) + 1)) (by positivity)
      exact ⟨t, ht⟩
    · intro hcond
      rintro _ ⟨u, rfl⟩
      rw [Metric.mem_closure_iff]
      intro ε hε
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (show 0 < ε / 2 by linarith)
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (γ.continuous.continuousAt (x := u)) (ε / 2) (by linarith)
      obtain ⟨q, hq⟩ := exists_ratUnitI_dist_lt u hδ_pos
      obtain ⟨t, ht⟩ := hcond q m
      refine ⟨w t, ⟨t, rfl⟩, ?_⟩
      have hd1 : dist (γ u) (γ (qToUnitI q)) < ε / 2 := by rw [dist_comm]; exact hδ hq
      have htri := dist_triangle (γ u) (γ (qToUnitI q)) (w t)
      linarith
  rw [heq]
  refine MeasurableSet.iInter fun q => MeasurableSet.iInter fun m => MeasurableSet.iUnion fun t => ?_
  have hcont : Continuous (fun p : (RatTimes → Plane) × C(UnitI, Plane) => dist (p.2 (qToUnitI q)) (p.1 t)) :=
    ((continuous_eval_const (qToUnitI q)).comp continuous_snd).dist
      ((continuous_apply t).comp continuous_fst)
  exact (isOpen_lt hcont continuous_const).measurableSet

/-- **Master Suslin Reduction:** Given `MeasurableSet {γ : C(UnitI, Plane) | dimH (range γ) ≤ d}`,
    the arc event `{w | ∃ γ, IsJordanArcIn (closure (range w)) γ ∧ dimH (range γ) ≤ d}` is
    `NullMeasurableSet` for every finite Borel measure `μ` on `RatTimes → Plane`! -/
theorem nullMeasurableSet_arcEvent_of_dimH_measurable (d : ℝ≥0∞)
    (hdim : ∀ [MeasurableSpace C(UnitI, Plane)] [BorelSpace C(UnitI, Plane)],
      MeasurableSet {γ : C(UnitI, Plane) | dimH (Set.range γ) ≤ d})
    (μ : Measure (RatTimes → Plane)) [IsFiniteMeasure μ] :
    NullMeasurableSet
      {w : RatTimes → Plane | ∃ γ : UnitI → Plane,
        OMA.S_burdzy_percolation_dimension_planar_brownian_trace.IsJordanArcIn (closure (Set.range w)) γ ∧
        dimH (Set.range γ) ≤ d} μ := by
  let _ : MeasurableSpace C(UnitI, Plane) := borel C(UnitI, Plane)
  have _ : BorelSpace C(UnitI, Plane) := ⟨rfl⟩
  let E : Set ((RatTimes → Plane) × C(UnitI, Plane)) :=
    {p | Set.range p.2 ⊆ closure (Set.range p.1)} ∩
    (Prod.snd ⁻¹' {γ : C(UnitI, Plane) | Function.Injective γ}) ∩
    (Prod.snd ⁻¹' {γ : C(UnitI, Plane) | dimH (Set.range γ) ≤ d})
  have hEm : MeasurableSet E :=
    (measurableSet_range_subset_closure.inter (measurableSet_injective.preimage measurable_snd)).inter
      (hdim.preimage measurable_snd)
  have hproj : Prod.fst '' E =
      {w : RatTimes → Plane | ∃ γ : UnitI → Plane,
        OMA.S_burdzy_percolation_dimension_planar_brownian_trace.IsJordanArcIn (closure (Set.range w)) γ ∧
        dimH (Set.range γ) ≤ d} := by
    ext w
    simp only [Set.mem_image, Set.mem_ofPred_eq, Prod.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro ⟨γ, ⟨⟨hsub, hinj⟩, hd⟩⟩
      exact ⟨γ, ⟨γ.continuous, hinj, hsub⟩, hd⟩
    · rintro ⟨γ, ⟨hcont, hinj, hsub⟩, hd⟩
      exact ⟨⟨γ, hcont⟩, ⟨⟨hsub, hinj⟩, hd⟩⟩
  rw [← hproj]
  exact analyticSet_nullMeasurableSet μ (hEm.analyticSet.image_of_continuous continuous_fst)

end ArcBorel

theorem OMA.solution :
    OMA.R_burdzy_percolation_dimension_planar_brownian_trace_R1.H1 := by
  intro μ _ n
  exact ArcBorel.nullMeasurableSet_arcEvent_of_dimH_measurable
    (1 + (1 / 2 : ENNReal) ^ n)
    (fun [_] [_] => DimHBorel.measurableSet_dimH_le (1 + (1 / 2 : ENNReal) ^ n))
    μ
