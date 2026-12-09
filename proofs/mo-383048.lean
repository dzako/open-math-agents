import OMAStatements.S_mo_383048

open Polynomial

lemma sqrt_neg_one_5 [Fact (Nat.Prime 5)] : ∃ z : ℤ_[5], z ^ 2 = -1 := by
  have h := hensels_lemma (p := 5) (F := (X ^ 2 + 1 : ℤ_[5][X])) (a := 2) ?_
  · obtain ⟨z, hz, -⟩ := h
    refine ⟨z, ?_⟩
    simp at hz
    linear_combination hz
  · simp
    have h5 : ‖(5 : ℤ_[5])‖ = (5:ℝ)⁻¹ := by
      have := PadicInt.norm_p (p := 5)
      exact_mod_cast this
    have h2 : ‖(2 : ℤ_[5])‖ = 1 := by
      have := (PadicInt.norm_natCast_eq_one_iff (p := 5) (n := 2)).2 (by norm_num)
      exact_mod_cast this
    have e1 : (2:ℤ_[5]) ^ 2 + 1 = 5 := by norm_num
    have e2 : (1:ℤ_[5]) + 1 = 2 := by norm_num
    rw [e1, e2, h5, h2]; norm_num

lemma zmod3_key : ∀ a : ZMod 3, a ^ 2 ≠ -1 := by decide

lemma no_sqrt_neg_one_3 [Fact (Nat.Prime 3)] (y : ℤ_[3]) (m : ℤ) (hm : m ≠ 0) :
    y ^ 2 + (m : ℤ_[3]) ^ 2 ≠ 0 := by
  intro h
  have hm' : ((m : ℤ_[3]) : ℚ_[3]) ≠ 0 := by
    rw [PadicInt.coe_intCast]; exact_mod_cast hm
  set z : ℚ_[3] := (y : ℚ_[3]) / ((m : ℤ_[3]) : ℚ_[3]) with hzdef
  have hz : z ^ 2 = -1 := by
    have h' : (y : ℚ_[3]) ^ 2 + ((m : ℤ_[3]) : ℚ_[3]) ^ 2 = 0 := by
      exact_mod_cast congrArg (fun t : ℤ_[3] => (t : ℚ_[3])) h
    rw [hzdef, div_pow]
    field_simp
    linear_combination h'
  have hn : ‖z‖ ≤ 1 := by
    have : ‖z‖ ^ 2 = 1 := by rw [← norm_pow, hz, norm_neg, norm_one]
    nlinarith [norm_nonneg z]
  set w : ℤ_[3] := ⟨z, hn⟩
  have hw : w ^ 2 = -1 := by
    apply Subtype.ext
    rw [PadicInt.coe_pow]
    simpa using hz
  have := congrArg PadicInt.toZMod hw
  simp only [map_pow, map_neg, map_one] at this
  exact zmod3_key _ this

lemma den_ne_zero {n : ℤ} (h : n ∈ OMA.S_mo_383048.denominators 5) : n ≠ 0 := by
  rintro rfl
  have : IsUnit ((Int.castRingHom (ZMod 5)) 0) := h
  simp at this
  exact absurd this (by decide)

theorem OMA.solution : type_of% @OMA.S_mo_383048.main := by
  rintro ⟨S, _, _, hG⟩
  have h5 : Fact (Nat.Prime 5) := ⟨by norm_num⟩
  have h3 : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  obtain ⟨e5⟩ := hG 5
  obtain ⟨e3⟩ := hG 3
  set M5 := (OMA.S_mo_383048.denominators 5).map (Int.castRingHom S) with hM5
  obtain ⟨i, hi⟩ := sqrt_neg_one_5
  obtain ⟨⟨s, t⟩, hst⟩ := IsLocalization.mk'_surjective M5 (e5.symm i)
  have hx : (e5.symm i) ^ 2 = -1 := by rw [← map_pow, hi, map_neg, map_one]
  have key : algebraMap S (Localization M5) (s ^ 2 + t ^ 2) = 0 := by
    have := IsLocalization.mk'_spec (Localization M5) s t
    simp only at hst
    rw [hst] at this
    rw [map_add, map_pow, map_pow, ← this, mul_pow, hx]; ring
  obtain ⟨c, hc⟩ := (IsLocalization.eq_iff_exists M5 (Localization M5)).1
    (key.trans (map_zero _).symm)
  obtain ⟨n, hn, hnc⟩ := Submonoid.mem_map.1 c.2
  obtain ⟨m, hm, hmt⟩ := Submonoid.mem_map.1 t.2
  let φ : S →+* ℤ_[3] := e3.toRingHom.comp
    (algebraMap S (Localization ((OMA.S_mo_383048.denominators 3).map (Int.castRingHom S))))
  have := congrArg φ hc
  rw [← hnc, ← hmt] at this
  simp only [mul_zero, map_zero, map_mul, map_add, map_pow, eq_intCast] at this
  rw [map_intCast φ n, map_intCast φ m] at this
  rcases mul_eq_zero.1 this with h | h
  · exact den_ne_zero hn (by exact_mod_cast h)
  · exact no_sqrt_neg_one_3 _ m (den_ne_zero hm) h
