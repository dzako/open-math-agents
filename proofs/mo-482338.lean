import OMAStatements.S_mo_482338
import Mathlib

namespace OMA_mo_482338_proof

private lemma abs_sin_add_int_mul_pi (y : ℝ) (k : ℤ) :
    |Real.sin (y + k * Real.pi)| = |Real.sin y| := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have h : y + (((n : ℤ) + 1 : ℤ) : ℝ) * Real.pi = (y + ((n : ℤ) : ℝ) * Real.pi) + Real.pi := by
      push_cast; ring
    rw [h, Real.sin_add_pi, abs_neg]
    exact ih
  | pred n ih =>
    have h : y + ((-(n : ℤ) - 1 : ℤ) : ℝ) * Real.pi = (y + ((-(n : ℤ) : ℤ) : ℝ) * Real.pi) - Real.pi := by
      push_cast; ring
    rw [h, Real.sin_sub_pi, abs_neg]
    exact ih

private lemma two_mul_abs_sub_round_le_abs_sin_pi (t : ℝ) :
    2 * |t - round t| ≤ |Real.sin (Real.pi * t)| := by
  set a : ℤ := round t
  set u : ℝ := t - a
  have hu_le : |u| ≤ 1 / 2 := abs_sub_round t
  have hpi_u : Real.pi * t = Real.pi * u + a * Real.pi := by
    dsimp only [u]
    ring
  rw [hpi_u, abs_sin_add_int_mul_pi]
  have hsin_abs : |Real.sin (Real.pi * u)| = Real.sin (Real.pi * |u|) := by
    by_cases h0 : 0 ≤ u
    · rw [abs_of_nonneg h0]
      have h1 : 0 ≤ Real.pi * u := mul_nonneg Real.pi_pos.le h0
      have h2 : Real.pi * u ≤ Real.pi := by nlinarith [Real.pi_pos, abs_of_nonneg h0 ▸ hu_le]
      exact abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1 h2)
    · push Not at h0
      have h1 : 0 ≤ Real.pi * (-u) := mul_nonneg Real.pi_pos.le (by linarith)
      have h2 : Real.pi * (-u) ≤ Real.pi := by
        have : -u ≤ 1 / 2 := by simpa [abs_of_neg h0] using hu_le
        nlinarith [Real.pi_pos]
      have hneg : Real.sin (Real.pi * u) = -Real.sin (Real.pi * (-u)) := by
        rw [mul_neg, Real.sin_neg, neg_neg]
      rw [hneg, abs_neg, abs_of_neg h0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi h1 h2)]
  rw [hsin_abs]
  have hy0 : 0 ≤ Real.pi * |u| := mul_nonneg Real.pi_pos.le (abs_nonneg u)
  have hy1 : Real.pi * |u| ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hu_le]
  have hjordan := Real.mul_le_sin hy0 hy1
  have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hmul : 2 / Real.pi * (Real.pi * |u|) = 2 * |u| := by field_simp [hpi_ne]
  linarith

private lemma part1 (x : ℝ)
    (hbad : ∃ c : ℝ, 0 < c ∧ ∀ (q : ℕ), 0 < q → ∀ a : ℤ, c ≤ (q : ℝ) ^ 2 * |x - (a : ℝ) / q|) :
    Summable (fun n => |OMA.S_mo_482338.term x n|) := by
  obtain ⟨c, hc_pos, hc⟩ := hbad
  have hbase : Summable (fun n : ℕ => (1 / (2 * c)) * (1 / (n : ℝ) ^ 2)) :=
    (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)).mul_left (1 / (2 * c))
  refine Summable.of_nonneg_of_le (fun n => abs_nonneg _) (fun n => ?_) hbase
  by_cases hn : n = 0
  · subst hn
    simp [OMA.S_mo_482338.term]
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hnr_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    set a : ℤ := round ((n : ℝ) * x)
    have hbad_n : c ≤ (n : ℝ) ^ 2 * |x - (a : ℝ) / (n : ℝ)| := hc n hn_pos a
    have hdiff : (n : ℝ) * |x - (a : ℝ) / (n : ℝ)| = |(n : ℝ) * x - (a : ℝ)| := by
      calc (n : ℝ) * |x - (a : ℝ) / (n : ℝ)|
          = |(n : ℝ)| * |x - (a : ℝ) / (n : ℝ)| := by rw [abs_of_pos hnr_pos]
        _ = |(n : ℝ) * (x - (a : ℝ) / (n : ℝ))| := (abs_mul _ _).symm
        _ = |(n : ℝ) * x - (a : ℝ)| := by congr 1; field_simp [hnr_pos.ne']
    have hround_lb : c / (n : ℝ) ≤ |(n : ℝ) * x - (a : ℝ)| := by
      rw [div_le_iff₀ hnr_pos]
      have : (n : ℝ) ^ 2 * |x - (a : ℝ) / (n : ℝ)| = (n : ℝ) * |(n : ℝ) * x - (a : ℝ)| := by
        rw [sq, mul_assoc, hdiff]
      linarith
    have hsin_lb : 2 * c / (n : ℝ) ≤ |Real.sin ((n : ℝ) * Real.pi * x)| := by
      have h1 := two_mul_abs_sub_round_le_abs_sin_pi ((n : ℝ) * x)
      have hmul : (n : ℝ) * Real.pi * x = Real.pi * ((n : ℝ) * x) := by ring
      rw [hmul]
      have h2 : 2 * c / (n : ℝ) ≤ 2 * |(n : ℝ) * x - (a : ℝ)| := by
        have : 2 * (c / (n : ℝ)) = 2 * c / (n : ℝ) := by ring
        linarith
      exact h2.trans h1
    have hden_lb : 2 * c * (n : ℝ) ^ 2 ≤ |(n : ℝ) ^ 3 * Real.sin ((n : ℝ) * Real.pi * x)| := by
      rw [abs_mul, abs_of_pos (pow_pos hnr_pos 3)]
      have hmul := mul_le_mul_of_nonneg_left hsin_lb (pow_pos hnr_pos 3).le
      have hsimp : (n : ℝ) ^ 3 * (2 * c / (n : ℝ)) = 2 * c * (n : ℝ) ^ 2 := by
        field_simp [hnr_pos.ne']
      linarith
    have hden_pos : 0 < 2 * c * (n : ℝ) ^ 2 := by positivity
    unfold OMA.S_mo_482338.term
    rw [abs_div, abs_one]
    have hinv : 1 / |(n : ℝ) ^ 3 * Real.sin ((n : ℝ) * Real.pi * x)| ≤ 1 / (2 * c * (n : ℝ) ^ 2) :=
      one_div_le_one_div_of_le hden_pos hden_lb
    have heq : 1 / (2 * c * (n : ℝ) ^ 2) = 1 / (2 * c) * (1 / (n : ℝ) ^ 2) := by ring
    linarith

private lemma liouville_large_approx {x : ℝ} (hL : Liouville x) (N : ℕ) :
    ∃ (a : ℤ) (b : ℕ), N ≤ b ∧ 1 < b ∧ x ≠ (a : ℝ) / b ∧ |x - (a : ℝ) / b| < 1 / (b : ℝ) ^ 4 := by
  have hirr : Irrational x := hL.irrational
  have hpos_dist : ∀ b : ℕ, 1 < b → ∃ d : ℝ, 0 < d ∧ ∀ a : ℤ, d ≤ |x - (a : ℝ) / b| := by
    intro b hb
    set a0 : ℤ := round ((b : ℝ) * x)
    have hbr : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hne : x ≠ (a0 : ℝ) / (b : ℝ) := by
      intro heq
      exact hirr ⟨(a0 : ℚ) / (b : ℚ), by push_cast; exact heq.symm⟩
    refine ⟨|x - (a0 : ℝ) / (b : ℝ)|, abs_pos.mpr (sub_ne_zero.mpr hne), fun a => ?_⟩
    have h1 : |(b : ℝ) * x - (a0 : ℝ)| ≤ |(b : ℝ) * x - (a : ℝ)| := by
      have hr : |(b : ℝ) * x - (a0 : ℝ)| ≤ 1 / 2 := abs_sub_round ((b : ℝ) * x)
      by_cases ha : a = a0
      · subst ha; exact le_rfl
      · have hdist : (1 : ℝ) ≤ |(a0 : ℝ) - (a : ℝ)| := by
          have hne_z : a0 - a ≠ 0 := sub_ne_zero.mpr (Ne.symm ha)
          have h1z : (1 : ℤ) ≤ |a0 - a| := Int.one_le_abs hne_z
          exact_mod_cast h1z
        have htri : |(a0 : ℝ) - (a : ℝ)| ≤ |(b : ℝ) * x - (a0 : ℝ)| + |(b : ℝ) * x - (a : ℝ)| := by
          calc |(a0 : ℝ) - (a : ℝ)| = |((b : ℝ) * x - (a : ℝ)) - ((b : ℝ) * x - (a0 : ℝ))| := by ring_nf
            _ ≤ |(b : ℝ) * x - (a : ℝ)| + |(b : ℝ) * x - (a0 : ℝ)| := abs_sub _ _
            _ = |(b : ℝ) * x - (a0 : ℝ)| + |(b : ℝ) * x - (a : ℝ)| := add_comm _ _
        linarith
    have hmul : ∀ z : ℤ, (b : ℝ) * |x - (z : ℝ) / (b : ℝ)| = |(b : ℝ) * x - (z : ℝ)| := by
      intro z
      calc (b : ℝ) * |x - (z : ℝ) / (b : ℝ)|
          = |(b : ℝ)| * |x - (z : ℝ) / (b : ℝ)| := by rw [abs_of_pos hbr]
        _ = |(b : ℝ) * (x - (z : ℝ) / (b : ℝ))| := (abs_mul _ _).symm
        _ = |(b : ℝ) * x - (z : ℝ)| := by congr 1; field_simp [hbr.ne']
    rw [← hmul a0, ← hmul a] at h1
    exact le_of_mul_le_mul_left h1 hbr
  have hex_delta : ∃ δ : ℝ, 0 < δ ∧ ∀ b : ℕ, 1 < b → b < N → ∀ a : ℤ, δ ≤ |x - (a : ℝ) / b| := by
    induction N with
    | zero => exact ⟨1, one_pos, fun b _ hb => by omega⟩
    | succ k ih =>
      obtain ⟨δ, hδ, hδ_le⟩ := ih
      by_cases hk : 1 < k
      · obtain ⟨dk, hdk, hdk_le⟩ := hpos_dist k hk
        refine ⟨min δ dk, lt_min hδ hdk, fun b hb hlt a => ?_⟩
        by_cases hbk : b = k
        · subst hbk; exact (min_le_right _ _).trans (hdk_le a)
        · exact (min_le_left _ _).trans (hδ_le b hb (by omega) a)
      · refine ⟨δ, hδ, fun b hb hlt a => hδ_le b hb (by omega) a⟩
  obtain ⟨δ, hδ_pos, hδ⟩ := hex_delta
  obtain ⟨m0, hm0⟩ := exists_pow_lt_of_lt_one hδ_pos (by norm_num : (1 / 2 : ℝ) < 1)
  set m : ℕ := max 4 m0
  obtain ⟨a, bZ, hb1Z, hneZ, hltZ⟩ := hL m
  set b : ℕ := bZ.toNat
  have hb_eq : (b : ℤ) = bZ := Int.toNat_of_nonneg (by omega)
  have hb_cast : (b : ℝ) = (bZ : ℝ) := by exact_mod_cast hb_eq
  have hb1 : 1 < b := by omega
  have hne : x ≠ (a : ℝ) / (b : ℝ) := by rwa [hb_cast]
  have hlt : |x - (a : ℝ) / (b : ℝ)| < 1 / (b : ℝ) ^ m := by rwa [hb_cast]
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
  have hpow_le : (1 : ℝ) / (b : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ m0 := by
    have h1 : (2 : ℝ) ^ m0 ≤ (b : ℝ) ^ m := by
      calc (2 : ℝ) ^ m0 ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) (le_max_right 4 m0)
        _ ≤ (b : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) hb2 m
    rw [one_div_pow]
    exact one_div_le_one_div_of_le (by positivity) h1
  have hNb : N ≤ b := by
    by_contra hltN
    push Not at hltN
    have h1 := hδ b hb1 hltN a
    linarith
  have h4 : (1 : ℝ) / (b : ℝ) ^ m ≤ 1 / (b : ℝ) ^ 4 := by
    apply one_div_le_one_div_of_le (by positivity)
    exact pow_le_pow_right₀ (by linarith) (le_max_left 4 m0)
  exact ⟨a, b, hNb, hb1, hne, lt_of_lt_of_le hlt h4⟩

private lemma part2 (x : ℝ) (hL : Liouville x) : ¬ Summable (OMA.S_mo_482338.term x) := by
  intro hs
  have htend := hs.tendsto_atTop_zero
  rw [Metric.tendsto_atTop] at htend
  obtain ⟨N, hN⟩ := htend (1 / Real.pi) (one_div_pos.mpr Real.pi_pos)
  obtain ⟨a, b, hNb, hb1, hne, hlt⟩ := liouville_large_approx hL N
  have hbr_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb2 : (2 : ℝ) ≤ (b : ℝ) := by exact_mod_cast (by omega : 2 ≤ b)
  have hdiff_ne : (b : ℝ) * x - (a : ℝ) ≠ 0 := by
    intro h0
    apply hne
    field_simp [hbr_pos.ne']
    linarith
  have hdiff_lt : |(b : ℝ) * x - (a : ℝ)| < 1 / (b : ℝ) ^ 3 := by
    have h1 : (b : ℝ) * |x - (a : ℝ) / (b : ℝ)| = |(b : ℝ) * x - (a : ℝ)| := by
      calc (b : ℝ) * |x - (a : ℝ) / (b : ℝ)|
          = |(b : ℝ)| * |x - (a : ℝ) / (b : ℝ)| := by rw [abs_of_pos hbr_pos]
        _ = |(b : ℝ) * (x - (a : ℝ) / (b : ℝ))| := (abs_mul _ _).symm
        _ = |(b : ℝ) * x - (a : ℝ)| := by congr 1; field_simp [hbr_pos.ne']
    have h2 : (b : ℝ) * |x - (a : ℝ) / (b : ℝ)| < (b : ℝ) * (1 / (b : ℝ) ^ 4) :=
      mul_lt_mul_of_pos_left hlt hbr_pos
    have h3 : (b : ℝ) * (1 / (b : ℝ) ^ 4) = 1 / (b : ℝ) ^ 3 := by
      field_simp [hbr_pos.ne']
    linarith
  have hsin_eq : |Real.sin ((b : ℝ) * Real.pi * x)| = |Real.sin (Real.pi * ((b : ℝ) * x - (a : ℝ)))| := by
    have hrew : (b : ℝ) * Real.pi * x = Real.pi * ((b : ℝ) * x - (a : ℝ)) + a * Real.pi := by ring
    rw [hrew, abs_sin_add_int_mul_pi]
  have hsin_pos : 0 < |Real.sin ((b : ℝ) * Real.pi * x)| := by
    rw [hsin_eq]
    have h1 : 0 < |(b : ℝ) * x - (a : ℝ)| := abs_pos.mpr hdiff_ne
    have h2 : |(b : ℝ) * x - (a : ℝ)| < 1 := by
      have hb8 : (8 : ℝ) ≤ (b : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 2) hb2 3
        norm_num at this
        exact this
      have : (1 : ℝ) / (b : ℝ) ^ 3 ≤ 1 / 8 :=
        one_div_le_one_div_of_le (by norm_num) hb8
      linarith
    have harg_pos : 0 < Real.pi * |(b : ℝ) * x - (a : ℝ)| := mul_pos Real.pi_pos h1
    have harg_lt : Real.pi * |(b : ℝ) * x - (a : ℝ)| < Real.pi := by nlinarith [Real.pi_pos]
    have hsin_nz : Real.sin (Real.pi * ((b : ℝ) * x - (a : ℝ))) ≠ 0 := by
      by_cases hsign : 0 < (b : ℝ) * x - (a : ℝ)
      · rw [abs_of_pos hsign] at harg_pos harg_lt
        exact (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
      · have hneg : (b : ℝ) * x - (a : ℝ) < 0 := lt_of_le_of_ne (le_of_not_gt hsign) hdiff_ne
        rw [abs_of_neg hneg] at harg_pos harg_lt
        have : Real.sin (Real.pi * ((b : ℝ) * x - (a : ℝ))) =
            -Real.sin (Real.pi * -((b : ℝ) * x - (a : ℝ))) := by
          rw [mul_neg, Real.sin_neg, neg_neg]
        rw [this]
        exact neg_ne_zero.mpr (Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt).ne'
    exact abs_pos.mpr hsin_nz
  have hsin_lt : |Real.sin ((b : ℝ) * Real.pi * x)| < Real.pi / (b : ℝ) ^ 3 := by
    rw [hsin_eq]
    calc |Real.sin (Real.pi * ((b : ℝ) * x - (a : ℝ)))|
        ≤ |Real.pi * ((b : ℝ) * x - (a : ℝ))| := Real.abs_sin_le_abs
      _ = Real.pi * |(b : ℝ) * x - (a : ℝ)| := by rw [abs_mul, abs_of_pos Real.pi_pos]
      _ < Real.pi * (1 / (b : ℝ) ^ 3) := mul_lt_mul_of_pos_left hdiff_lt Real.pi_pos
      _ = Real.pi / (b : ℝ) ^ 3 := by ring
  have hden_pos : 0 < |(b : ℝ) ^ 3 * Real.sin ((b : ℝ) * Real.pi * x)| := by
    rw [abs_mul, abs_of_pos (pow_pos hbr_pos 3)]
    exact mul_pos (pow_pos hbr_pos 3) hsin_pos
  have hden_lt : |(b : ℝ) ^ 3 * Real.sin ((b : ℝ) * Real.pi * x)| < Real.pi := by
    rw [abs_mul, abs_of_pos (pow_pos hbr_pos 3)]
    have h1 := mul_lt_mul_of_pos_left hsin_lt (pow_pos hbr_pos 3)
    have h2 : (b : ℝ) ^ 3 * (Real.pi / (b : ℝ) ^ 3) = Real.pi := by field_simp [hbr_pos.ne']
    linarith
  have hterm_gt : 1 / Real.pi < |OMA.S_mo_482338.term x b| := by
    unfold OMA.S_mo_482338.term
    rw [abs_div, abs_one]
    exact one_div_lt_one_div_of_lt hden_pos hden_lt
  have hterm_lt : |OMA.S_mo_482338.term x b| < 1 / Real.pi := by
    simpa [Real.dist_eq] using hN b hNb
  linarith

end OMA_mo_482338_proof

theorem OMA.solution : type_of% @OMA.S_mo_482338.main := by
  intro x
  exact ⟨OMA_mo_482338_proof.part1 x, OMA_mo_482338_proof.part2 x⟩
