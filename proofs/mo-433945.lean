import OMAStatements.S_mo_433945

namespace OMA_mo_433945

open MeasureTheory Set Filter OMA.S_mo_433945
open scoped Topology

private lemma shuffle_iter_eq_self {a b x : ℝ} (hab : a ≤ b) (hbx : b < x) (k : ℕ) :
    (shuffle a b)^[k] x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih]
    unfold shuffle
    have h1 : ¬ x < a := not_lt.mpr (le_trans hab hbx.le)
    have h2 : ¬ x ≤ b := not_le.mpr hbx
    simp [h1, h2]

private lemma deck_Ioc_toReal {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b ≤ 1) :
    (deck (Ioc b 1)).toReal = 1 - b := by
  unfold deck
  rw [Measure.restrict_apply measurableSet_Ioc]
  have hinter : Ioc b 1 ∩ Icc 0 1 = Ioc b 1 := by
    ext x
    simp only [mem_inter_iff, mem_Ioc, mem_Icc]
    constructor
    · exact fun h => h.1
    · intro h
      exact ⟨h, ⟨le_trans hb0 h.1.le, h.2⟩⟩
  rw [hinter, Real.volume_Ioc, ENNReal.toReal_ofReal (sub_nonneg.mpr hb1)]

private lemma not_weakMixing_shuffle {a b : ℝ} (ha0 : 0 < a) (hab : a ≤ b) (hb1 : b < 1) :
    ¬ WeakMixing (shuffle a b) := by
  intro hwm
  have hb0 : 0 < b := lt_of_lt_of_le ha0 hab
  set A : Set ℝ := Ioc b 1
  have hlim := hwm A A measurableSet_Ioc measurableSet_Ioc
  have hA_inter : ∀ k : ℕ, A ∩ (shuffle a b)^[k] ⁻¹' A = A := by
    intro k
    ext x
    simp only [mem_inter_iff, mem_preimage, A, mem_Ioc]
    constructor
    · exact fun h => h.1
    · intro hx
      refine ⟨hx, ?_⟩
      rw [shuffle_iter_eq_self hab hx.1 k]
      exact hx
  have hmeasA : (deck A).toReal = 1 - b := deck_Ioc_toReal hb0.le hb1.le
  set c : ℝ := b * (1 - b)
  have hc_pos : 0 < c := mul_pos hb0 (sub_pos.mpr hb1)
  have hconst : ∀ n : ℕ, 1 ≤ n →
      (∑ k ∈ Finset.range n,
        |(deck (A ∩ (shuffle a b)^[k] ⁻¹' A)).toReal - (deck A).toReal * (deck A).toReal|) /
        (n : ℝ) = c := by
    intro n hn
    have hterm : ∀ k : ℕ,
        |(deck (A ∩ (shuffle a b)^[k] ⁻¹' A)).toReal - (deck A).toReal * (deck A).toReal| = c := by
      intro k
      rw [hA_inter k, hmeasA]
      have heq : (1 - b) - (1 - b) * (1 - b) = c := by
        dsimp only [c]; ring
      rw [heq, abs_of_pos hc_pos]
    simp_rw [hterm, Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [hn_ne]
  have hlim_c : Tendsto (fun n : ℕ =>
      (∑ k ∈ Finset.range n,
        |(deck (A ∩ (shuffle a b)^[k] ⁻¹' A)).toReal - (deck A).toReal * (deck A).toReal|) /
        (n : ℝ)) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (by filter_upwards [eventually_ge_atTop 1] with n hn; exact (hconst n hn).symm)
  have hc0 : c = 0 := tendsto_nhds_unique hlim_c hlim
  linarith

private lemma ae_mem_Ioo_deck : ∀ᵐ y ∂deck, y ∈ Ioo (0 : ℝ) 1 := by
  unfold deck
  rw [ae_restrict_iff' measurableSet_Icc]
  have hzero : volume ({(0 : ℝ), 1} : Set ℝ) = 0 :=
    (Set.toFinite ({(0 : ℝ), 1} : Set ℝ)).measure_zero volume
  have hae : ∀ᵐ y ∂volume, y ∉ ({(0 : ℝ), 1} : Set ℝ) := by
    rw [ae_iff]
    have hset : {a : ℝ | ¬ a ∉ ({(0 : ℝ), 1} : Set ℝ)} = ({(0 : ℝ), 1} : Set ℝ) := by
      ext a
      exact not_not
    rw [hset]
    exact hzero
  filter_upwards [hae] with y hy hyIcc
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hy
  exact ⟨lt_of_le_of_ne hyIcc.1 (Ne.symm hy.1), lt_of_le_of_ne hyIcc.2 hy.2⟩

private theorem main_proof : type_of% @OMA.S_mo_433945.main := by
  filter_upwards [ae_mem_Ioo_deck] with y hy
  filter_upwards [ae_mem_Ioo_deck] with z hz
  have hmin_pos : 0 < min y z := lt_min hy.1 hz.1
  have hmax_lt1 : max y z < 1 := max_lt hy.2 hz.2
  exact not_weakMixing_shuffle hmin_pos (min_le_max) hmax_lt1

end OMA_mo_433945

theorem OMA.solution : type_of% @OMA.S_mo_433945.main := OMA_mo_433945.main_proof
