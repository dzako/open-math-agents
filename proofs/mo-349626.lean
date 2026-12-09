import OMAStatements.S_mo_349626
import Mathlib
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_349626.main) := by
  intro h
  let s : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 2)
  have hs0 : ∀ n, 0 < s n := fun n => by positivity
  have hs1 : ∀ n, s n < 1 := fun n => by
    show 1 / ((n : ℝ) + 2) < 1
    rw [div_lt_one (by positivity)]; have : (0:ℝ) ≤ n := Nat.cast_nonneg n; linarith
  have hsm : ∀ n, s (n + 1) ≤ s n := fun n => by
    show 1 / (((n + 1 : ℕ) : ℝ) + 2) ≤ 1 / ((n : ℝ) + 2)
    apply one_div_le_one_div_of_le (by positivity); push_cast; linarith
  let r : ℕ → ℝ := fun n => 1 - s n
  let c : ℕ → ℝ := fun n => -s n
  have hr : ∀ n, 0 < r n := fun n => by have := hs1 n; show 0 < 1 - s n; linarith
  have hmem : ∀ n (x y : ℝ), (x, y) ∈ OMA.S_mo_349626.circleDisk (c n) (r n) ↔
      (x + s n) ^ 2 + y ^ 2 ≤ (1 - s n) ^ 2 := by
    intro n x y
    show (x - -s n) ^ 2 + y ^ 2 ≤ (1 - s n) ^ 2 ↔ _
    rw [sub_neg_eq_add]
  have hmono : ∀ n, OMA.S_mo_349626.circleDisk (c n) (r n) ⊆
      OMA.S_mo_349626.circleDisk (c (n + 1)) (r (n + 1)) := by
    rintro n ⟨x, y⟩ hxy
    rw [hmem] at hxy ⊢
    have h0 := hs0 n; have h1 := hs1 n; have h2 := hsm n; have h3 := hs0 (n + 1)
    have hx : 0 ≤ 1 + x := by nlinarith [sq_nonneg y, sq_nonneg (x + s n)]
    nlinarith [mul_le_mul_of_nonneg_right h2 hx]
  have hW := h c r hr hmono
  set U := ⋃ n, OMA.S_mo_349626.circleDisk (c n) (r n) with hU
  have notU : ∀ x y : ℝ, x ^ 2 + y ^ 2 = 1 → x ≠ -1 → (x, y) ∉ U := by
    intro x y hxy hx hin
    obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hin
    rw [hmem] at hn
    have h0 := hs0 n; have h1 := hs1 n
    have hx1 : 0 ≤ 1 + x := by nlinarith [sq_nonneg y, sq_nonneg (x + s n)]
    have : s n * (1 + x) ≤ 0 := by nlinarith
    have : 1 + x ≤ 0 := by
      by_contra hc; push Not at hc; nlinarith [mul_pos h0 hc]
    exact hx (by linarith)
  have inU : ∀ x y : ℝ, x ^ 2 + y ^ 2 < 1 → (x, y) ∈ U := by
    intro x y hxy
    have hx1 : 0 < 1 + x := by nlinarith [sq_nonneg y, sq_nonneg (1 + x)]
    set δ := (1 - x ^ 2 - y ^ 2) / (2 * (1 + x)) with hδ
    have hδ0 : 0 < δ := div_pos (by linarith) (by linarith)
    obtain ⟨n, hn⟩ := exists_nat_gt (1 / δ)
    refine Set.mem_iUnion.mpr ⟨n, ?_⟩
    rw [hmem]
    have hsn : s n < δ := by
      show 1 / ((n : ℝ) + 2) < δ
      rw [div_lt_iff₀ (by positivity)]
      rw [div_lt_iff₀ hδ0] at hn
      nlinarith
    have : 2 * s n * (1 + x) ≤ 1 - x ^ 2 - y ^ 2 := by
      have := mul_lt_mul_of_pos_right hsn (by positivity : (0:ℝ) < 2 * (1 + x))
      rw [hδ, div_mul_cancel₀ _ (by positivity)] at this
      nlinarith
    nlinarith
  have hp0 : ((-1 : ℝ), (0 : ℝ)) ∈ U := Set.mem_iUnion.mpr ⟨0, by rw [hmem]; nlinarith⟩
  obtain ⟨K, hK, hKn⟩ := hW.exists_compact_mem_nhds (⟨(-1, 0), hp0⟩ : U)
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hKn
  set b := min (ε / 2) (1 / 2) with hbdef
  have hb0 : 0 < b := lt_min (by linarith) (by norm_num)
  have hb1 : b ≤ 1 / 2 := min_le_right _ _
  have hbε : b ≤ ε / 2 := min_le_left _ _
  set a := -Real.sqrt (1 - b ^ 2) with hadef
  have hnn : 0 ≤ 1 - b ^ 2 := by nlinarith
  have ha2 : a ^ 2 = 1 - b ^ 2 := by rw [hadef, neg_sq, Real.sq_sqrt hnn]
  have hsq1 : Real.sqrt (1 - b ^ 2) ≤ 1 := by
    rw [Real.sqrt_le_one]; nlinarith
  have hsqlo : 1 - b ≤ Real.sqrt (1 - b ^ 2) := by
    rw [Real.le_sqrt (by linarith) hnn]; nlinarith
  have hsqlt : Real.sqrt (1 - b ^ 2) < 1 := by
    rw [Real.sqrt_lt' (by norm_num)]; nlinarith
  have ha_lo : -1 ≤ a := by rw [hadef]; linarith
  have ha_hi : a + 1 ≤ b := by rw [hadef]; linarith
  have ha_ne : a ≠ -1 := by rw [hadef]; intro h; linarith
  have hqU : (a, b) ∉ U := notU a b (by rw [ha2]; ring) ha_ne
  have hKc : IsClosed (Subtype.val '' K) := (hK.image continuous_subtype_val).isClosed
  let t : ℕ → ℝ := fun m => 1 - 1 / ((m : ℝ) + 1)
  have ht : Filter.Tendsto t Filter.atTop (nhds 1) := by
    have := (tendsto_const_nhds (x := (1:ℝ))).sub (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    simpa only [sub_zero] using this
  have ht01 : ∀ m, 0 ≤ t m ∧ t m < 1 := by
    intro m
    have h1 : 0 < 1 / ((m : ℝ) + 1) := by positivity
    have h2 : 1 / ((m : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]; have : (0:ℝ) ≤ m := Nat.cast_nonneg m; linarith
    exact ⟨by show 0 ≤ 1 - 1 / ((m : ℝ) + 1); linarith, by show 1 - 1 / ((m : ℝ) + 1) < 1; linarith⟩
  have hqm : ∀ m, (t m * a, t m * b) ∈ U := by
    intro m
    apply inU
    have := ht01 m
    have e : (t m * a) ^ 2 + (t m * b) ^ 2 = t m ^ 2 * (a ^ 2 + b ^ 2) := by ring
    rw [e, ha2]
    nlinarith
  have htend : Filter.Tendsto (fun m => (t m * a, t m * b)) Filter.atTop (nhds (a, b)) := by
    have h1 := ht.mul_const a
    have h2 := ht.mul_const b
    rw [one_mul] at h1 h2
    exact h1.prodMk_nhds h2
  have hev : ∀ᶠ m in Filter.atTop, (t m * a, t m * b) ∈ Subtype.val '' K := by
    filter_upwards [ht.eventually (Ioi_mem_nhds (show 1 - ε / 2 < 1 by linarith))] with m hm
    refine ⟨⟨(t m * a, t m * b), hqm m⟩, hball ?_, rfl⟩
    have h01 := ht01 m
    have hm' : 1 - ε / 2 < t m := hm
    rw [Metric.mem_ball, Subtype.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
    simp only
    apply max_lt
    · rw [abs_lt]; constructor
      · nlinarith
      · nlinarith [mul_le_mul_of_nonneg_left ha_lo (by linarith : (0:ℝ) ≤ 1 - t m)]
    · rw [sub_zero, abs_lt]; constructor <;> nlinarith
  have hq := hKc.mem_of_tendsto htend hev
  obtain ⟨⟨q, hq'⟩, _, hqq⟩ := hq
  simp only at hqq
  rw [hqq] at hq'
  exact hqU hq'
