import OMAStatements.S_mo_401037
import Mathlib

open MeasureTheory ENNReal Set

namespace MO401037Lemmas

noncomputable def Bf (x δ : ℝ) : Set ℝ :=
  if x = 0 then Ioo (-δ) (min δ (δ ^ 2)) else Ioo (x - δ) (x + δ)

lemma Bf_sub (x δ : ℝ) : Bf x δ ⊆ Ioo (x - δ) (x + δ) := by
  unfold Bf
  split_ifs with h
  · subst h
    exact Ioo_subset_Ioo (by simp) (by simp)
  · exact subset_rfl

lemma Bf_sup (x δ : ℝ) (hδ : 0 < δ) : Ioo (x - δ) x ⊆ Bf x δ := by
  unfold Bf
  split_ifs with h
  · subst h
    exact Ioo_subset_Ioo (by simp) (le_min (le_of_lt hδ) (by positivity))
  · exact Ioo_subset_Ioo le_rfl (by linarith)

lemma Bf_open (x δ : ℝ) : IsOpen (Bf x δ) := by
  unfold Bf; split_ifs <;> exact isOpen_Ioo

lemma Bf_bdd (x δ : ℝ) : Bornology.IsBounded (Bf x δ) := by
  unfold Bf; split_ifs <;> exact Metric.isBounded_Ioo _ _

lemma Bf_mono (x : ℝ) {δ₁ δ₂ : ℝ} (h0 : 0 < δ₁) (h : δ₁ < δ₂) : Bf x δ₁ ⊆ Bf x δ₂ := by
  unfold Bf
  split_ifs
  · exact Ioo_subset_Ioo (by linarith) (min_le_min h.le (by nlinarith))
  · exact Ioo_subset_Ioo (by linarith) (by linarith)

lemma Bf_union (x : ℝ) : ⋃ δ ∈ Ioi (0 : ℝ), Bf x δ = univ := by
  ext t
  simp only [mem_iUnion, mem_univ, iff_true, mem_Ioi]
  have h1 := le_abs_self t
  have h2 := neg_abs_le t
  have h3 := le_abs_self x
  have h4 := neg_abs_le x
  have h5 := abs_nonneg t
  have h6 := abs_nonneg x
  refine ⟨|t| + |x| + 1, by positivity, ?_⟩
  unfold Bf
  split_ifs with h
  · subst h
    simp only [abs_zero] at *
    constructor
    · linarith
    · rw [lt_min_iff]
      constructor
      · linarith
      · nlinarith
  · constructor <;> linarith

lemma Bf_inter (x : ℝ) : ⋂ δ ∈ Ioi (0 : ℝ), Bf x δ = {x} := by
  ext z
  simp only [mem_iInter, mem_Ioi, mem_singleton_iff]
  constructor
  · intro h
    by_contra hne
    have hpos : 0 < |z - x| := abs_pos.mpr (sub_ne_zero.mpr hne)
    have hz := Bf_sub x (|z - x| / 2) (h _ (by positivity))
    simp only [mem_Ioo] at hz
    have : |z - x| < |z - x| / 2 := abs_lt.mpr ⟨by linarith [hz.1], by linarith [hz.2]⟩
    linarith [this]
  · rintro rfl δ hδ
    unfold Bf
    split_ifs with h
    · subst h
      exact ⟨by simpa using hδ, lt_min hδ (by positivity)⟩
    · exact ⟨by linarith, by linarith⟩

lemma starBall_sub (x δ : ℝ) (hδ : 0 < δ) :
    OMA.S_mo_401037.starBall Bf x δ ⊆ Ioo (x - 3 * δ) (x + 3 * δ) := by
  intro z hz
  simp only [OMA.S_mo_401037.starBall, mem_iUnion, mem_ofPred_eq] at hz
  obtain ⟨y, ⟨w, hw1, hw2⟩, hz⟩ := hz
  have a1 := Bf_sub x δ hw1
  have a2 := Bf_sub y δ hw2
  have a3 := Bf_sub y δ hz
  simp only [mem_Ioo] at a1 a2 a3 ⊢
  constructor <;> linarith [a1.1, a1.2, a2.1, a2.2, a3.1, a3.2]

lemma vol_star (x δ : ℝ) (hδ : 0 < δ) :
    volume (OMA.S_mo_401037.starBall Bf x δ) ≤ 6 * volume (Bf x δ) := by
  calc volume (OMA.S_mo_401037.starBall Bf x δ) ≤ volume (Ioo (x - 3 * δ) (x + 3 * δ)) :=
        measure_mono (starBall_sub x δ hδ)
    _ = ENNReal.ofReal (6 * δ) := by rw [Real.volume_Ioo]; congr 1; ring
    _ = 6 * ENNReal.ofReal δ := by
        rw [ENNReal.ofReal_mul (by norm_num)]; simp
    _ ≤ 6 * volume (Bf x δ) := by
        gcongr
        calc ENNReal.ofReal δ = volume (Ioo (x - δ) x) := by
              rw [Real.volume_Ioo]; congr 1; ring
          _ ≤ volume (Bf x δ) := measure_mono (Bf_sup x δ hδ)

noncomputable def ff (ε : ℝ) : ℝ → ℝ := (Ioo 0 ε).indicator (fun _ => (1 : ℝ))

lemma lint_ff (ε : ℝ) (s : Set ℝ) : ∫⁻ t in s, ‖ff ε t‖ₑ = volume (Ioo 0 ε ∩ s) := by
  have : (fun t => ‖ff ε t‖ₑ) = (Ioo 0 ε).indicator (1 : ℝ → ℝ≥0∞) := by
    funext t
    by_cases h : t ∈ Ioo 0 ε <;> simp [ff, h]
  rw [this, lintegral_indicator_one measurableSet_Ioo, Measure.restrict_apply measurableSet_Ioo]

lemma ff_loc (ε : ℝ) : LocallyIntegrable (ff ε) volume := by
  have : Integrable (ff ε) volume := by
    unfold ff
    rw [integrable_indicator_iff measurableSet_Ioo]
    exact integrableOn_const (by simp)
  exact this.locallyIntegrable

lemma avg_zero_le (η : ℝ) (hη : 0 < η) (hη1 : η ≤ 1) (δ : ℝ) (hδ : 0 < δ) :
    OMA.S_mo_401037.avg Bf (ff (η ^ 2)) 0 δ ≤ ENNReal.ofReal η := by
  unfold OMA.S_mo_401037.avg
  simp only [lint_ff]
  have hB : Bf 0 δ = Ioo (-δ) (min δ (δ ^ 2)) := by simp [Bf]
  set m := min δ (δ ^ 2) with hm
  have hvol : volume (Bf 0 δ) = ENNReal.ofReal (m + δ) := by
    rw [hB, Real.volume_Ioo]; congr 1; ring
  have hmpos : 0 < m := lt_min hδ (by positivity)
  have hineq : min m (η ^ 2) ≤ η * (m + δ) := by
    rcases le_total δ 1 with h | h
    · have hm2 : m = δ ^ 2 := min_eq_right (by nlinarith)
      rcases le_total δ η with h2 | h2
      · calc min m (η ^ 2) ≤ m := min_le_left _ _
          _ = δ ^ 2 := hm2
          _ ≤ η * (m + δ) := by nlinarith
      · calc min m (η ^ 2) ≤ η ^ 2 := min_le_right _ _
          _ ≤ η * (m + δ) := by nlinarith
    · have hm2 : m = δ := min_eq_left (by nlinarith)
      calc min m (η ^ 2) ≤ η ^ 2 := min_le_right _ _
        _ ≤ η * (m + δ) := by nlinarith
  apply ENNReal.div_le_of_le_mul
  rw [hvol, ← ENNReal.ofReal_mul hη.le]
  calc volume (Ioo 0 (η ^ 2) ∩ Bf 0 δ) ≤ volume (Ioo 0 (min m (η ^ 2))) := by
        apply measure_mono
        rintro z ⟨hz1, hz2⟩
        rw [hB] at hz2
        exact ⟨hz1.1, lt_min hz2.2 hz1.2⟩
    _ = ENNReal.ofReal (min m (η ^ 2)) := by rw [Real.volume_Ioo]; simp
    _ ≤ ENNReal.ofReal (η * (m + δ)) := ENNReal.ofReal_le_ofReal hineq

lemma avg_big (η : ℝ) (hη : 0 < η) :
    ENNReal.ofReal (1 / 2) ≤ OMA.S_mo_401037.avg Bf (ff (η ^ 2)) (η ^ 2 / 2) (η ^ 2) := by
  have hε : 0 < η ^ 2 := by positivity
  have hB : Bf (η ^ 2 / 2) (η ^ 2) = Ioo (η ^ 2 / 2 - η ^ 2) (η ^ 2 / 2 + η ^ 2) := by
    simp only [Bf]
    rw [if_neg (by positivity)]
  unfold OMA.S_mo_401037.avg
  simp only [lint_ff]
  have hsub : Ioo 0 (η ^ 2) ∩ Bf (η ^ 2 / 2) (η ^ 2) = Ioo 0 (η ^ 2) := by
    apply inter_eq_left.mpr
    rw [hB]
    exact Ioo_subset_Ioo (by linarith) (by linarith)
  rw [hsub, hB, Real.volume_Ioo, Real.volume_Ioo, ENNReal.le_div_iff_mul_le]
  · rw [← ENNReal.ofReal_mul (by norm_num)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  · left; simp; nlinarith
  · left; simp

end MO401037Lemmas

open MO401037Lemmas in
theorem OMA.solution : type_of% @OMA.S_mo_401037.main := by
  refine ⟨Bf, fun x δ hδ => ⟨Bf_open x δ, Bf_bdd x δ⟩, fun x δ₁ δ₂ h0 h => Bf_mono x h0 h,
    Bf_union, Bf_inter, ⟨6, by simp, fun x δ hδ => vol_star x δ hδ⟩, ?_⟩
  intro C hC
  set c := C.toReal with hc
  have hCe : C = ENNReal.ofReal c := (ENNReal.ofReal_toReal hC).symm
  have hc0 : 0 ≤ c := ENNReal.toReal_nonneg
  set η : ℝ := 1 / (2 * c + 4) with hη
  have hηpos : 0 < η := by positivity
  have hη1 : η ≤ 1 := by
    rw [hη, div_le_one (by positivity)]; linarith
  refine ⟨ff (η ^ 2), ff_loc _, 0, ?_⟩
  have hM : OMA.S_mo_401037.M Bf (ff (η ^ 2)) 0 ≤ ENNReal.ofReal η := by
    unfold OMA.S_mo_401037.M
    exact iSup₂_le fun δ hδ => avg_zero_le η hηpos hη1 δ hδ
  have hMt : OMA.S_mo_401037.avg Bf (ff (η ^ 2)) (η ^ 2 / 2) (η ^ 2) ≤
      OMA.S_mo_401037.Mt Bf (ff (η ^ 2)) 0 := by
    have hx : (0 : ℝ) ∈ Bf (η ^ 2 / 2) (η ^ 2) := by
      have : Bf (η ^ 2 / 2) (η ^ 2) = Ioo (η ^ 2 / 2 - η ^ 2) (η ^ 2 / 2 + η ^ 2) := by
        simp only [Bf]
        rw [if_neg (by positivity)]
      rw [this]
      constructor <;> nlinarith [sq_pos_of_pos hηpos]
    unfold OMA.S_mo_401037.Mt
    exact le_iSup_of_le (η ^ 2 / 2) (le_iSup_of_le (η ^ 2)
      (le_iSup_of_le (by positivity) (le_iSup_of_le hx le_rfl)))
  have hlt : C * ENNReal.ofReal η < ENNReal.ofReal (1 / 2) := by
    rw [hCe, ← ENNReal.ofReal_mul hc0]
    rw [ENNReal.ofReal_lt_ofReal_iff (by norm_num)]
    rw [hη]
    rw [← mul_div_assoc, mul_one, div_lt_div_iff₀ (by positivity) (by norm_num)]
    nlinarith
  calc C * OMA.S_mo_401037.M Bf (ff (η ^ 2)) 0 ≤ C * ENNReal.ofReal η := by gcongr
    _ < ENNReal.ofReal (1 / 2) := hlt
    _ ≤ _ := (avg_big η hηpos).trans hMt
