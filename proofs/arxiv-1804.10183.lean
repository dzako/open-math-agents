import OMAStatements.S_arxiv_1804_10183
import Mathlib

open MeasureTheory ProbabilityTheory Set

namespace OMA.P1804_10183

theorem meas_all {m : ℕ} (S : Set (Fin m → ℤ)) : MeasurableSet S :=
  Set.Countable.measurableSet (Set.to_countable S)

theorem law {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (x : ℕ → Ω → ℤ)
    (hm : ∀ i, Measurable (x i)) (hind : iIndepFun x μ) (hid : ∀ i, IdentDistrib (x i) (x 0) μ μ)
    {m : ℕ} (g : Fin m → ℕ) (hg : Function.Injective g) :
    μ.map (fun ω (i : Fin m) => x (g i) ω) = Measure.pi (fun _ : Fin m => μ.map (x 0)) := by
  rw [(hind.precomp hg).map_fun_eq_pi_map (fun i => (hm _).aemeasurable)]
  congr 1
  funext i
  exact (hid (g i)).map_eq

theorem eq_meas {Ω : Type} [MeasurableSpace Ω] (μ : Measure Ω) (x : ℕ → Ω → ℤ)
    (hm : ∀ i, Measurable (x i)) (hind : iIndepFun x μ) (hid : ∀ i, IdentDistrib (x i) (x 0) μ μ)
    {m : ℕ} (g g' : Fin m → ℕ) (hg : Function.Injective g) (hg' : Function.Injective g')
    (S : Set (Fin m → ℤ)) :
    μ ((fun ω (i : Fin m) => x (g i) ω) ⁻¹' S) = μ ((fun ω (i : Fin m) => x (g' i) ω) ⁻¹' S) := by
  have h1 : Measurable (fun ω (i : Fin m) => x (g i) ω) := measurable_pi_lambda _ fun i => hm _
  have h2 : Measurable (fun ω (i : Fin m) => x (g' i) ω) := measurable_pi_lambda _ fun i => hm _
  rw [← Measure.map_apply h1 (meas_all S), ← Measure.map_apply h2 (meas_all S),
    law μ x hm hind hid g hg, law μ x hm hind hid g' hg']

end OMA.P1804_10183

open MeasureTheory ProbabilityTheory Set OMA.P1804_10183 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1804_10183.main := by
  intro Ω _ μ _ x hm hind hid j n hjn
  -- the vectors
  let V1 : Ω → Fin j → ℤ := fun ω i => x (i.rev : ℕ) ω
  let V2 : Ω → Fin (n - j) → ℤ := fun ω i => x (j + i.val) ω
  let R : Set (Fin j → ℤ) := {v | ∀ k : Fin j, 0 ≤ OMA.S_arxiv_1804_10183.prefixSum v k}
  let F : Set (Fin (n - j) → ℤ) :=
    {v | ∀ k : Fin (n - j), OMA.S_arxiv_1804_10183.prefixSum v k < 0}
  have hrev : Function.Injective (fun i : Fin j => (i.rev : ℕ)) :=
    fun a b h => Fin.rev_injective (Fin.ext h)
  have hval : ∀ m, Function.Injective (fun i : Fin m => (i : ℕ)) := fun m => Fin.val_injective
  have hsh : Function.Injective (fun i : Fin (n - j) => j + (i : ℕ)) := by
    intro a b h; exact Fin.ext (by simpa using h)
  have hrec : μ (V1 ⁻¹' R) = μ ((fun ω (i : Fin j) => x (i : ℕ) ω) ⁻¹' R) :=
    eq_meas μ x hm hind hid _ _ hrev (hval j) R
  have hlad : μ (V2 ⁻¹' F) = μ ((fun ω (i : Fin (n - j)) => x (i : ℕ) ω) ⁻¹' F) :=
    eq_meas μ x hm hind hid _ _ hsh (hval (n - j)) F
  -- independence
  have hdisj : Disjoint (Finset.range j) (Finset.Ico j n) := by
    rw [Finset.disjoint_left]; intro a ha hb
    simp only [Finset.mem_range, Finset.mem_Ico] at ha hb; omega
  have hI := hind.indepFun_finset (Finset.range j) (Finset.Ico j n) hdisj hm
  let φ : (Finset.range j → ℤ) → (Fin j → ℤ) := fun w i =>
    w ⟨(i.rev : ℕ), Finset.mem_range.mpr i.rev.isLt⟩
  let ψ : (Finset.Ico j n → ℤ) → (Fin (n - j) → ℤ) := fun w i =>
    w ⟨j + (i : ℕ), Finset.mem_Ico.mpr ⟨by omega, by have := i.isLt; omega⟩⟩
  have hφ : Measurable φ := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hψ : Measurable ψ := measurable_pi_lambda _ fun i => measurable_pi_apply _
  have hI2 : IndepFun V1 V2 μ := hI.comp hφ hψ
  have hmul : μ (V1 ⁻¹' R ∩ V2 ⁻¹' F) = μ (V1 ⁻¹' R) * μ (V2 ⁻¹' F) :=
    hI2.measure_inter_preimage_eq_mul _ _ (meas_all R) (meas_all F)
  refine ⟨?_, ?_⟩
  · show μ (V1 ⁻¹' R ∩ V2 ⁻¹' F) = μ (V1 ⁻¹' R) *
      μ ((fun ω (i : Fin (n - j)) => x (i : ℕ) ω) ⁻¹' F)
    rw [hmul, hlad]
  · show μ (V1 ⁻¹' R) * μ ((fun ω (i : Fin (n - j)) => x (i : ℕ) ω) ⁻¹' F) =
      μ ((fun ω (i : Fin j) => x (i : ℕ) ω) ⁻¹' R) *
        μ ((fun ω (i : Fin (n - j)) => x (i : ℕ) ω) ⁻¹' F)
    rw [hrec]
