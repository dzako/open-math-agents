import OMAStatements.S_arxiv_2010_15830
import Mathlib

open MeasureTheory
open scoped ENNReal

namespace OMA.X201015830

open OMA.S_arxiv_2010_15830

theorem msSite {d : ℕ} (s : Set (Site d)) : MeasurableSet s :=
  Set.Countable.measurableSet (Set.to_countable s)

theorem msAt {d : ℕ} (n : ℕ) (s : Set (Site d)) : MeasurableSet {p : Path d | p n ∈ s} :=
  (measurable_pi_apply n) (msSite s)

theorem msEscape {d : ℕ} (A : Finset (Site d)) : MeasurableSet (escape A) := by
  have : escape A = ⋂ m : ℕ, {p : Path d | p (m + 1) ∈ ((A : Set (Site d))ᶜ)} := by
    ext p; simp [escape]
  rw [this]
  exact MeasurableSet.iInter fun m => msAt (m + 1) _

theorem msShift {d : ℕ} (n : ℕ) : Measurable (fun p : Path d => fun j => p (n + j)) :=
  measurable_pi_lambda _ (fun j => measurable_pi_apply (n + j))

def E {d : ℕ} (A : Finset (Site d)) (n : ℕ) (x : Site d) : Set (Path d) :=
  {p | p n = x ∧ (fun j => p (n + j)) ∈ escape A}

theorem msE {d : ℕ} (A : Finset (Site d)) (n : ℕ) (x : Site d) : MeasurableSet (E A n x) := by
  have : E A n x = {p : Path d | p n ∈ ({x} : Set (Site d))} ∩
      (fun p : Path d => fun j => p (n + j)) ⁻¹' escape A := by
    ext p; simp [E]
  rw [this]
  exact (msAt n _).inter (msShift n (msEscape A))

def F {d : ℕ} (A : Finset (Site d)) (n : ℕ) : Set (Path d) := ⋃ x ∈ A, E A n x

theorem msF {d : ℕ} (A : Finset (Site d)) (n : ℕ) : MeasurableSet (F A n) :=
  Finset.measurableSet_biUnion A (fun x _ => msE A n x)

theorem disjE {d : ℕ} (A : Finset (Site d)) (n : ℕ) :
    Set.PairwiseDisjoint (↑A : Set (Site d)) (E A n) := by
  intro x _ y _ hxy
  rw [Function.onFun, Set.disjoint_left]
  rintro p ⟨h1, _⟩ ⟨h2, _⟩
  exact hxy (h1.symm.trans h2)

theorem memF {d : ℕ} {A : Finset (Site d)} {n : ℕ} {p : Path d} (h : p ∈ F A n) :
    p n ∈ A ∧ ∀ m, p (n + (m + 1)) ∉ A := by
  simp only [F, Set.mem_iUnion] at h
  obtain ⟨x, hx, h1, h2⟩ := h
  exact ⟨h1 ▸ hx, fun m => h2 m⟩

theorem disjF {d : ℕ} (A : Finset (Site d)) :
    Pairwise (Function.onFun Disjoint (F A)) := by
  intro n n' hnn
  rw [Function.onFun, Set.disjoint_left]
  intro p h1 h2
  have a1 := memF h1
  have a2 := memF h2
  rcases lt_or_gt_of_ne hnn with h | h
  · apply a1.2 (n' - n - 1)
    have : n + (n' - n - 1 + 1) = n' := by omega
    rw [this]; exact a2.1
  · apply a2.2 (n - n' - 1)
    have : n' + (n - n' - 1 + 1) = n := by omega
    rw [this]; exact a1.1

theorem hitAe {d : ℕ} (X : Walk d) (z : Site d) (A : Finset (Site d)) :
    hit A =ᵐ[X.law z] ⋃ n, F A n := by
  rw [Filter.eventuallyEq_set]
  filter_upwards [X.transient z A] with p hp
  obtain ⟨N, hN⟩ := hp
  constructor
  · rintro ⟨t, ht⟩
    have htN : t ≤ N := by
      by_contra hc
      exact hN t (by omega) ht
    let m := Nat.findGreatest (fun k => p k ∈ A) N
    have hm : p m ∈ A := Nat.findGreatest_spec (P := fun k => p k ∈ A) htN ht
    have hmN : m ≤ N := Nat.findGreatest_le N
    simp only [Set.mem_iUnion, F]
    refine ⟨m, p m, hm, rfl, ?_⟩
    intro k hk
    by_cases hk2 : m + (k + 1) ≤ N
    · exact Nat.findGreatest_is_greatest (P := fun k => p k ∈ A) (by omega) hk2 hk
    · exact hN _ (by omega) hk
  · intro h
    simp only [Set.mem_iUnion] at h
    obtain ⟨n, hn⟩ := h
    exact ⟨n, (memF hn).1⟩

theorem lastExit {d : ℕ} (X : Walk d) (z : Site d) (A : Finset (Site d)) :
    X.law z (hit A) = ∑ x ∈ A, green X z x * X.law x (escape A) := by
  rw [measure_congr (hitAe X z A), measure_iUnion (disjF A) (msF A)]
  have h1 : ∀ n, X.law z (F A n) = ∑ x ∈ A, X.law z (atSite n x) * X.law x (escape A) := by
    intro n
    rw [F, measure_biUnion_finset (disjE A n) (fun x _ => msE A n x)]
    refine Finset.sum_congr rfl (fun x _ => ?_)
    exact X.markov z x n (escape A) (msEscape A)
  simp_rw [h1]
  rw [Summable.tsum_finsetSum (fun i _ => ENNReal.summable)]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [ENNReal.tsum_mul_right]
  rfl

theorem form1 {d : ℕ} (X : Walk d) (A B : Finset (Site d)) :
    crossTerm X A B = (2 * (d : ℝ≥0∞)) * ∑ x ∈ A, X.law x (escape A) * X.law x (hit B) := by
  rw [crossTerm]
  congr 1
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [lastExit, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  ring

theorem form2 {d : ℕ} (X : Walk d) (hs : ∀ x y, green X x y = green X y x)
    (A B : Finset (Site d)) :
    crossTerm X A B = (2 * (d : ℝ≥0∞)) * ∑ y ∈ B, X.law y (escape B) * X.law y (hit A) := by
  rw [crossTerm]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun y _ => ?_)
  rw [lastExit, Finset.mul_sum]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  rw [hs]
  ring

theorem hitMono {d : ℕ} {A A' : Finset (Site d)} (h : A ⊆ A') : hit A ⊆ hit A' := by
  rintro p ⟨n, hn⟩
  exact ⟨n, h hn⟩

end OMA.X201015830

open OMA.S_arxiv_2010_15830 OMA.X201015830 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2010_15830.main := by
  intro d X hs _ A A' B B' hA hB
  have hp := X.probability
  have h1 : crossTerm X A B ≤ crossTerm X A' B := by
    rw [form2 X hs, form2 X hs]
    gcongr with y hy
    exact hitMono hA
  have h2 : crossTerm X A' B ≤ crossTerm X A' B' := by
    rw [form1, form1]
    gcongr with x hx
    exact hitMono hB
  have hfin : crossTerm X A' B' ≠ ⊤ := by
    rw [form1]
    refine ENNReal.mul_ne_top (ENNReal.mul_ne_top ENNReal.ofNat_ne_top (ENNReal.natCast_ne_top d)) ?_
    refine ENNReal.sum_ne_top.2 (fun x _ => ENNReal.mul_ne_top ?_ ?_)
    · exact measure_ne_top _ _
    · exact measure_ne_top _ _
  exact ENNReal.toReal_mono hfin (h1.trans h2)
