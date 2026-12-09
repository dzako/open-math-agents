import OMAReductions.R_wp_hadwiger_conjecture_R1

open OMA.S_wp_hadwiger_conjecture OMA.R_wp_hadwiger_conjecture_R1

/-!
Proof of Levi's theorem (1955) for planar convex bodies (`wp-hadwiger-conjecture.R1.H1`).
-/

private noncomputable def unitDir (θ : ℝ) : Fin 2 → ℝ := ![Real.cos θ, Real.sin θ]

private def dot2 (u x : Fin 2 → ℝ) : ℝ := u 0 * x 0 + u 1 * x 1

private def normalCone (K : Set (Fin 2 → ℝ)) (p : Fin 2 → ℝ) : Set ℝ :=
  { θ : ℝ | ∀ x ∈ K, dot2 (unitDir θ) x ≤ dot2 (unitDir θ) p }

private def openNormal (K : Set (Fin 2 → ℝ)) (p : Fin 2 → ℝ) : Set ℝ :=
  { θ : ℝ | ∃ a b : ℝ, a < θ ∧ θ < b ∧ b - a < Real.pi ∧
    a ∈ normalCone K p ∧ b ∈ normalCone K p }

private lemma dot2_add_right (u x y : Fin 2 → ℝ) :
    dot2 u (x + y) = dot2 u x + dot2 u y := by
  simp only [dot2, Pi.add_apply]; ring

private lemma dot2_smul_right (u : Fin 2 → ℝ) (c : ℝ) (x : Fin 2 → ℝ) :
    dot2 u (c • x) = c * dot2 u x := by
  simp only [dot2, Pi.smul_apply, smul_eq_mul]; ring

private lemma dot2_neg_right (u x : Fin 2 → ℝ) :
    dot2 u (-x) = -dot2 u x := by
  simp only [dot2, Pi.neg_apply]; ring

private lemma dot2_unitDir_self (θ : ℝ) :
    dot2 (unitDir θ) (unitDir θ) = 1 := by
  simp only [dot2, unitDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  simpa [sq] using Real.cos_sq_add_sin_sq θ

private lemma dot2_unitDir_unitDir (θ u : ℝ) :
    dot2 (unitDir θ) (unitDir u) = Real.cos (θ - u) := by
  simp only [dot2, unitDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [Real.cos_sub]

private lemma unitDir_add_pi (θ : ℝ) :
    unitDir (θ + Real.pi) = -unitDir θ := by
  ext i
  fin_cases i <;> simp [unitDir, Real.cos_add_pi, Real.sin_add_pi]

private lemma unitDir_add_two_pi_mul (θ : ℝ) (m : ℤ) :
    unitDir (θ + m * (2 * Real.pi)) = unitDir θ := by
  ext i
  fin_cases i <;> simp [unitDir, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-! ### Part 1: Affine invariance and the unit square -/

private lemma coveredBy_mono_three_four {K : Set (Fin 2 → ℝ)} (h : CoveredBy K 3) :
    CoveredBy K 4 := by
  obtain ⟨s, v, hs, hcov⟩ := h
  refine ⟨fun i => if hi : i.val < 3 then s ⟨i.val, hi⟩ else s 0,
    fun i => if hi : i.val < 3 then v ⟨i.val, hi⟩ else v 0, ?_, ?_⟩
  · intro i
    by_cases hi : i.val < 3
    · simp [hi, hs]
    · simp [hi, hs]
  · intro y hy
    obtain ⟨j, x, hx, rfl⟩ := Set.mem_iUnion.1 (hcov hy)
    refine Set.mem_iUnion.2 ⟨⟨j.val, by omega⟩, x, hx, ?_⟩
    simp [j.isLt]

private lemma coveredBy_affine_image {K : Set (Fin 2 → ℝ)} {m : ℕ}
    (f : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) (h : CoveredBy K m) :
    CoveredBy (f '' K) m := by
  obtain ⟨s, v, hs, hcov⟩ := h
  have hlin : ∀ z : Fin 2 → ℝ, f z = f.linear z + f 0 := by
    intro z
    have h := f.map_vadd (0 : Fin 2 → ℝ) z
    rw [vadd_eq_add, vadd_eq_add, add_zero] at h
    exact h
  refine ⟨s, fun i => f (v i) - s i • f 0, hs, ?_⟩
  rintro _ ⟨y, hy, rfl⟩
  obtain ⟨i, x, hx, rfl⟩ := Set.mem_iUnion.1 (hcov hy)
  refine Set.mem_iUnion.2 ⟨i, f x, ⟨x, hx, rfl⟩, ?_⟩
  dsimp only
  rw [hlin (s i • x + v i), hlin x, hlin (v i), map_add, map_smul]
  ext k
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private lemma coveredBy_affine_iff {K : Set (Fin 2 → ℝ)} {m : ℕ}
    (f : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) :
    CoveredBy (f '' K) m ↔ CoveredBy K m := by
  constructor
  · intro h
    have h' := coveredBy_affine_image f.symm h
    rwa [Set.image_image, show (fun x => f.symm (f x)) = id from funext f.symm_apply_apply,
      Set.image_id] at h'
  · exact coveredBy_affine_image f

private lemma isParallelepiped_affine_iff {K : Set (Fin 2 → ℝ)}
    (f : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ)) :
    IsParallelepiped (f '' K) ↔ IsParallelepiped K := by
  constructor
  · rintro ⟨g, hg⟩
    refine ⟨g.trans f.symm, ?_⟩
    ext y
    simp only [AffineEquiv.trans_apply, Set.mem_image]
    constructor
    · intro hy
      have hfy : f y ∈ g '' {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := hg ▸ ⟨y, hy, rfl⟩
      obtain ⟨z, hz, hgz⟩ := hfy
      exact ⟨z, hz, by rw [hgz, f.symm_apply_apply]⟩
    · rintro ⟨z, hz, rfl⟩
      have hgz : g z ∈ f '' K := hg.symm ▸ ⟨z, hz, rfl⟩
      obtain ⟨w, hw, hfw⟩ := hgz
      rwa [← hfw, f.symm_apply_apply]
  · rintro ⟨g, rfl⟩
    refine ⟨g.trans f, ?_⟩
    rw [Set.image_image]
    rfl

private lemma unitSquare_coveredBy_four :
    CoveredBy {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} 4 := by
  refine ⟨fun _ => 3 / 4, ![ ![0, 0], ![1 / 4, 0], ![0, 1 / 4], ![1 / 4, 1 / 4] ],
    fun _ => by norm_num, ?_⟩
  intro y hy
  have hy0 := hy 0
  have hy1 := hy 1
  by_cases h0 : y 0 ≤ 1 / 2 <;> by_cases h1 : y 1 ≤ 1 / 2
  · refine Set.mem_iUnion.2 ⟨0, ![4 / 3 * y 0, 4 / 3 * y 1], ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> constructor <;> linarith [hy0.1, hy0.2, hy1.1, hy1.2]
    · ext i; fin_cases i <;> simp <;> ring
  · refine Set.mem_iUnion.2 ⟨2, ![4 / 3 * y 0, 4 / 3 * (y 1 - 1 / 4)], ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> constructor <;> linarith [hy0.1, hy0.2, hy1.1, hy1.2]
    · ext i; fin_cases i <;> simp <;> ring
  · refine Set.mem_iUnion.2 ⟨1, ![4 / 3 * (y 0 - 1 / 4), 4 / 3 * y 1], ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> constructor <;> linarith [hy0.1, hy0.2, hy1.1, hy1.2]
    · ext i; fin_cases i <;> simp <;> ring
  · refine Set.mem_iUnion.2 ⟨3, ![4 / 3 * (y 0 - 1 / 4), 4 / 3 * (y 1 - 1 / 4)], ?_, ?_⟩
    · intro i; fin_cases i <;> simp <;> constructor <;> linarith [hy0.1, hy0.2, hy1.1, hy1.2]
    · ext i; fin_cases i <;> simp <;> ring

private lemma unitSquare_not_coveredBy_three :
    ¬ CoveredBy {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} 3 := by
  rintro ⟨s, v, hs, hcov⟩
  let c : Fin 4 → Fin 2 → ℝ := ![ ![0, 0], ![1, 0], ![0, 1], ![1, 1] ]
  have hc : ∀ j : Fin 4, c j ∈ {x : Fin 2 → ℝ | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1} := by
    intro j i
    fin_cases j <;> fin_cases i <;> norm_num [c]
  have hpick : ∀ j : Fin 4, ∃ i : Fin 3, ∃ x ∈ {x : Fin 2 → ℝ | ∀ k, x k ∈ Set.Icc (0 : ℝ) 1},
      s i • x + v i = c j := by
    intro j
    exact Set.mem_iUnion.1 (hcov (hc j))
  choose g x hx hgx using hpick
  obtain ⟨j₁, j₂, hne, hgeq⟩ := Fintype.exists_ne_map_eq_of_card_lt g (by decide)
  have hdiff : ∃ k : Fin 2, |c j₁ k - c j₂ k| = 1 := by
    by_contra h
    push Not at h
    have h0 := h 0
    have h1 := h 1
    fin_cases j₁ <;> fin_cases j₂ <;> simp [c] at h0 h1 hne
  obtain ⟨k, hk⟩ := hdiff
  have heq : c j₁ k - c j₂ k = s (g j₁) * (x j₁ k - x j₂ k) := by
    have h1 := congrFun (hgx j₁) k
    have h2 := congrFun (hgx j₂) k
    rw [← hgeq] at h2
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h1 h2
    linarith
  have hxb : |x j₁ k - x j₂ k| ≤ 1 := by
    have h1 := hx j₁ k
    have h2 := hx j₂ k
    rw [abs_le]
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hs0 := (hs (g j₁)).1
  have hs1 := (hs (g j₁)).2
  rw [heq, abs_mul, abs_of_pos hs0] at hk
  nlinarith

/-! ### Part 2: Boltyanski illumination-to-covering lemma -/

private lemma convex_segment_mem_interior {K : Set (Fin 2 → ℝ)} (hK : Convex ℝ K)
    {x y : Fin 2 → ℝ} (hx : x ∈ K) (hy : y ∈ interior K) {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    (1 - t) • x + t • y ∈ interior K := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hy ⊢
  obtain ⟨r, hr, hball⟩ := hy
  refine ⟨t * r, mul_pos ht0 hr, ?_⟩
  intro z hz
  rw [Metric.mem_ball] at hz
  let w : Fin 2 → ℝ := y + t⁻¹ • (z - ((1 - t) • x + t • y))
  have hw_ball : w ∈ Metric.ball y r := by
    rw [Metric.mem_ball, dist_eq_norm]
    have hrew : w - y = t⁻¹ • (z - ((1 - t) • x + t • y)) := by simp [w]
    rw [hrew, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht0), ← dist_eq_norm]
    exact (inv_mul_lt_iff₀ ht0).mpr hz
  have hwK : w ∈ K := hball hw_ball
  have hz_eq : z = (1 - t) • x + t • w := by
    ext i
    simp only [w, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    field_simp [ht0.ne']
    ring
  rw [hz_eq]
  exact hK hx hwK (by linarith) ht0.le (by ring)

private lemma coveredBy_of_illumination {K : Set (Fin 2 → ℝ)} (hcomp : IsCompact K)
    (hK : Convex ℝ K) (hne : K.Nonempty) (m : ℕ) (d : Fin m → Fin 2 → ℝ)
    (hill : ∀ p ∈ K, ∃ i : Fin m, ∃ t : ℝ, 0 < t ∧ p + t • d i ∈ interior K) :
    CoveredBy K m := by
  let U : ℕ → Set (Fin 2 → ℝ) := fun n =>
    ⋃ i : Fin m, (fun x => x + ((1 : ℝ) / (n + 1)) • d i) ⁻¹' interior K
  have hUopen : ∀ n, IsOpen (U n) := fun n =>
    isOpen_iUnion fun i => isOpen_interior.preimage (continuous_id.add continuous_const)
  have hUcov : K ⊆ ⋃ n : ℕ, U n := by
    intro p hp
    obtain ⟨i, t, ht, hint⟩ := hill p hp
    obtain ⟨n, hn⟩ := exists_nat_gt t⁻¹
    have hstep : (1 : ℝ) / (n + 1) ≤ t := by
      rw [div_le_iff₀ (by positivity)]
      have h1 : t⁻¹ < (n : ℝ) + 1 := by linarith
      have := (inv_lt_iff_one_lt_mul₀' ht).mp h1
      linarith
    have hlam0 : 0 < ((1 : ℝ) / (n + 1)) / t := by positivity
    have hlam1 : ((1 : ℝ) / (n + 1)) / t ≤ 1 := (div_le_one ht).mpr hstep
    have hseg := convex_segment_mem_interior hK hp hint hlam0 hlam1
    have heq : (1 - ((1 : ℝ) / (n + 1)) / t) • p + (((1 : ℝ) / (n + 1)) / t) • (p + t • d i) =
        p + ((1 : ℝ) / (n + 1)) • d i := by
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ht.ne']
      ring
    rw [heq] at hseg
    exact Set.mem_iUnion.2 ⟨n, Set.mem_iUnion.2 ⟨i, hseg⟩⟩
  obtain ⟨F, hFcov⟩ := hcomp.elim_finite_subcover U hUopen hUcov
  let N : ℕ := F.sup id
  let ε : ℝ := (1 : ℝ) / (N + 1)
  have hε0 : 0 < ε := by positivity
  have huni : ∀ p ∈ K, ∃ i : Fin m, p + ε • d i ∈ interior K := by
    intro p hp
    obtain ⟨n, hnF, hpn⟩ := Set.mem_iUnion₂.1 (hFcov hp)
    obtain ⟨i, hpi⟩ := Set.mem_iUnion.1 hpn
    have hnN : n ≤ N := Finset.le_sup (f := id) hnF
    have hle : ε ≤ (1 : ℝ) / (n + 1) := by
      apply one_div_le_one_div_of_le (by positivity)
      exact_mod_cast Nat.succ_le_succ hnN
    have ht0 : (0 : ℝ) < (1 : ℝ) / (n + 1) := by positivity
    have hlam0 : 0 < ε / ((1 : ℝ) / (n + 1)) := by positivity
    have hlam1 : ε / ((1 : ℝ) / (n + 1)) ≤ 1 := (div_le_one ht0).mpr hle
    have hseg := convex_segment_mem_interior hK hp hpi hlam0 hlam1
    have heq : (1 - ε / ((1 : ℝ) / (n + 1))) • p +
        (ε / ((1 : ℝ) / (n + 1))) • (p + ((1 : ℝ) / (n + 1)) • d i) = p + ε • d i := by
      ext k
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp [ht0.ne']
      ring
    rw [heq] at hseg
    exact ⟨i, hseg⟩
  have hball_pt : ∀ p : K, ∃ i : Fin m, ∃ r : ℝ, 0 < r ∧
      Metric.ball (p.1 + ε • d i) (2 * r) ⊆ K := by
    intro p
    obtain ⟨i, hi⟩ := huni p.1 p.2
    rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at hi
    obtain ⟨R, hR, hRsub⟩ := hi
    refine ⟨i, R / 2, by positivity, ?_⟩
    simpa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)] using hRsub
  choose ip rp hrp hsubp using hball_pt
  have hBcov : K ⊆ ⋃ p : K, Metric.ball p.1 (rp p) := fun q hq =>
    Set.mem_iUnion.2 ⟨⟨q, hq⟩, Metric.mem_ball_self (hrp ⟨q, hq⟩)⟩
  obtain ⟨G, hGcov⟩ := hcomp.elim_finite_subcover (fun p : K => Metric.ball p.1 (rp p))
    (fun _ => Metric.isOpen_ball) hBcov
  have hGne : G.Nonempty := by
    obtain ⟨q, hq⟩ := hne
    obtain ⟨p, hpG, _⟩ := Set.mem_iUnion₂.1 (hGcov hq)
    exact ⟨p, hpG⟩
  let ρ : ℝ := G.inf' hGne rp
  have hρ0 : 0 < ρ := (Finset.lt_inf'_iff hGne).2 (fun p _ => hrp p)
  have hball_uni : ∀ q ∈ K, ∃ i : Fin m, Metric.ball (q + ε • d i) ρ ⊆ K := by
    intro q hq
    obtain ⟨p, hpG, hqp⟩ := Set.mem_iUnion₂.1 (hGcov hq)
    refine ⟨ip p, fun z hz => hsubp p ?_⟩
    rw [Metric.mem_ball] at hqp hz ⊢
    have hρle : ρ ≤ rp p := Finset.inf'_le rp hpG
    have htr : dist (q + ε • d (ip p)) (p.1 + ε • d (ip p)) = dist q p.1 := by
      simp [dist_eq_norm]
    calc dist z (p.1 + ε • d (ip p))
        ≤ dist z (q + ε • d (ip p)) + dist (q + ε • d (ip p)) (p.1 + ε • d (ip p)) :=
          dist_triangle _ _ _
      _ < ρ + rp p := by linarith [htr]
      _ ≤ 2 * rp p := by linarith
  obtain ⟨R, hR⟩ := hcomp.isBounded.subset_ball (0 : Fin 2 → ℝ)
  let M : ℝ := max R 1
  have hM0 : 0 < M := lt_of_lt_of_le one_pos (le_max_right R 1)
  have hMbd : ∀ q ∈ K, ‖q‖ ≤ M := fun q hq => by
    have h1 : ‖q‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using hR hq
    exact le_trans h1.le (le_max_left R 1)
  let lam : ℝ := (2 * M + ρ) / (2 * M + 2 * ρ)
  have hlam0 : 0 < lam := by positivity
  have hlam1 : lam < 1 := by
    rw [div_lt_one (by positivity)]
    linarith
  refine ⟨fun _ => lam, fun i => -(lam * ε) • d i, fun _ => ⟨hlam0, hlam1⟩, ?_⟩
  intro q hq
  obtain ⟨i, hball⟩ := hball_uni q hq
  let x : Fin 2 → ℝ := lam⁻¹ • q + ε • d i
  have hxK : x ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : x - (q + ε • d i) = (lam⁻¹ - 1) • q := by
      ext k
      simp only [x, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
      ring
    have hinv : lam⁻¹ - 1 = ρ / (2 * M + ρ) := by
      dsimp [lam]
      field_simp [show (2 * M + ρ) ≠ 0 by positivity, show (2 * M + 2 * ρ) ≠ 0 by positivity]
      ring
    rw [hsub, norm_smul, Real.norm_eq_abs, hinv, abs_of_pos (by positivity)]
    calc ρ / (2 * M + ρ) * ‖q‖ ≤ ρ / (2 * M + ρ) * M :=
          mul_le_mul_of_nonneg_left (hMbd q hq) (by positivity)
      _ < ρ := by
          rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
          nlinarith
  refine Set.mem_iUnion.2 ⟨i, x, hxK, ?_⟩
  ext k
  simp only [x, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  field_simp [hlam0.ne']
  ring

/-! ### Part 3: Dual characterization of illumination via Hahn-Banach -/

private lemma exists_angle_unit {u v : ℝ} (huv : u ^ 2 + v ^ 2 = 1) :
    ∃ θ ∈ Set.Icc (-Real.pi) Real.pi, Real.cos θ = u ∧ Real.sin θ = v := by
  have hu1 : -1 ≤ u := by nlinarith [sq_nonneg v]
  have hu2 : u ≤ 1 := by nlinarith [sq_nonneg v]
  have hsq : Real.sqrt (1 - u ^ 2) = |v| := by
    rw [show (1 : ℝ) - u ^ 2 = v ^ 2 by linarith, Real.sqrt_sq_eq_abs]
  by_cases hv : 0 ≤ v
  · refine ⟨Real.arccos u, ⟨by linarith [Real.arccos_nonneg u, Real.pi_pos], Real.arccos_le_pi u⟩,
      Real.cos_arccos hu1 hu2, ?_⟩
    rw [Real.sin_arccos, hsq, abs_of_nonneg hv]
  · push Not at hv
    refine ⟨-Real.arccos u, ⟨by linarith [Real.arccos_le_pi u],
      by linarith [Real.arccos_nonneg u, Real.pi_pos]⟩, ?_, ?_⟩
    · rw [Real.cos_neg, Real.cos_arccos hu1 hu2]
    · rw [Real.sin_neg, Real.sin_arccos, hsq, abs_of_neg hv, neg_neg]

private lemma mem_closure_interior_of_convex {K : Set (Fin 2 → ℝ)} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty) {x : Fin 2 → ℝ} (hx : x ∈ K) :
    x ∈ closure (interior K) := by
  obtain ⟨y, hy⟩ := hint
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨n, hn⟩ := exists_nat_gt (‖y - x‖ / ε)
  let t : ℝ := 1 / (n + 1 : ℝ)
  have ht0 : 0 < t := by positivity
  have ht1 : t ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith
  refine ⟨(1 - t) • x + t • y, convex_segment_mem_interior hK hx hy ht0 ht1, ?_⟩
  rw [dist_eq_norm]
  have hsub : x - ((1 - t) • x + t • y) = -(t • (y - x)) := by
    ext k; simp only [Pi.add_apply, Pi.sub_apply, Pi.neg_apply, Pi.smul_apply, smul_eq_mul]; ring
  rw [hsub, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos ht0]
  have h1 : ‖y - x‖ < ε * ((n : ℝ) + 1) := by
    have := (div_lt_iff₀ hε).mp hn
    nlinarith
  dsimp [t]
  rw [one_div_mul_eq_div, div_lt_iff₀ (by positivity)]
  linarith

private lemma illuminates_of_normalCone_neg {K : Set (Fin 2 → ℝ)} (hK : Convex ℝ K)
    (hint : (interior K).Nonempty) {p d : Fin 2 → ℝ} (hp : p ∈ K)
    (hneg : ∀ θ ∈ normalCone K p, dot2 (unitDir θ) d < 0) :
    ∃ t : ℝ, 0 < t ∧ p + t • d ∈ interior K := by
  by_contra hnot
  push Not at hnot
  have hstep : ∀ n : ℕ, ∃ θ ∈ Set.Icc (-Real.pi) Real.pi,
      (∀ x ∈ K, dot2 (unitDir θ) x ≤ dot2 (unitDir θ) (p + ((1 : ℝ) / (n + 1)) • d)) ∧
      0 ≤ dot2 (unitDir θ) d := by
    intro n
    let t : ℝ := (1 : ℝ) / (n + 1)
    have ht0 : 0 < t := by positivity
    let q : Fin 2 → ℝ := p + t • d
    have hq : q ∉ interior K := hnot t ht0
    obtain ⟨f, hf⟩ := geometric_hahn_banach_point_open hK.interior isOpen_interior hq
    let a : ℝ := -f ![1, 0]
    let b : ℝ := -f ![0, 1]
    have hf_eq : ∀ z : Fin 2 → ℝ, -f z = a * z 0 + b * z 1 := by
      intro z
      have hz : z = z 0 • (![1, 0] : Fin 2 → ℝ) + z 1 • (![0, 1] : Fin 2 → ℝ) := by
        ext i; fin_cases i <;> simp
      conv_lhs => rw [hz]
      simp only [map_add, map_smul, smul_eq_mul, a, b]
      ring
    have hab_ne : a ^ 2 + b ^ 2 ≠ 0 := by
      intro h0
      have ha0 : a = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      have hb0 : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg b]
      obtain ⟨y, hy⟩ := hint
      have := hf y hy
      have hy0 : -f y = 0 := by rw [hf_eq y, ha0, hb0]; ring
      have hq0 : -f q = 0 := by rw [hf_eq q, ha0, hb0]; ring
      linarith
    have hr0 : 0 < Real.sqrt (a ^ 2 + b ^ 2) := Real.sqrt_pos.mpr (lt_of_le_of_ne (by positivity) hab_ne.symm)
    let r : ℝ := Real.sqrt (a ^ 2 + b ^ 2)
    have huv : (a / r) ^ 2 + (b / r) ^ 2 = 1 := by
      rw [div_pow, div_pow, ← add_div, Real.sq_sqrt (by positivity), div_self hab_ne]
    obtain ⟨θ, hθI, hcos, hsin⟩ := exists_angle_unit huv
    have hdot_eq : ∀ z : Fin 2 → ℝ, dot2 (unitDir θ) z = (-f z) / r := by
      intro z
      rw [hf_eq z]
      simp only [dot2, unitDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
        hcos, hsin]
      ring
    have hle : ∀ x ∈ K, dot2 (unitDir θ) x ≤ dot2 (unitDir θ) q := by
      intro x hx
      have hxcl : x ∈ closure (interior K) := mem_closure_interior_of_convex hK hint hx
      have hcont : Continuous (fun z : Fin 2 → ℝ => dot2 (unitDir θ) z) := by
        unfold dot2; fun_prop
      have hsub : interior K ⊆ {z : Fin 2 → ℝ | dot2 (unitDir θ) z ≤ dot2 (unitDir θ) q} := by
        intro y hy
        rw [Set.mem_ofPred_eq, hdot_eq y, hdot_eq q]
        exact (div_le_div_iff_of_pos_right hr0).mpr (neg_le_neg (hf y hy).le)
      exact (isClosed_le hcont continuous_const).closure_subset_iff.mpr hsub hxcl
    have hd0 : 0 ≤ dot2 (unitDir θ) d := by
      have hp_le := hle p hp
      rw [show q = p + t • d from rfl, dot2_add_right, dot2_smul_right] at hp_le
      nlinarith
    exact ⟨θ, hθI, hle, hd0⟩
  choose θ hθI hθle hθd using hstep
  obtain ⟨θ₀, _, φ, hφmono, hφlim⟩ := isCompact_Icc.tendsto_subseq hθI
  have hcont_dir : Continuous unitDir := by
    rw [continuous_pi_iff]
    intro i; fin_cases i <;> simp [unitDir] <;> fun_prop
  have hmem : θ₀ ∈ normalCone K p := by
    intro x hx
    have h1 : Filter.Tendsto (fun n => dot2 (unitDir (θ (φ n))) x) Filter.atTop
        (nhds (dot2 (unitDir θ₀) x)) := by
      have hc : Continuous (fun α : ℝ => dot2 (unitDir α) x) := by
        unfold dot2 unitDir; simp; fun_prop
      exact (hc.tendsto θ₀).comp hφlim
    have h2 : Filter.Tendsto (fun n => dot2 (unitDir (θ (φ n)))
        (p + ((1 : ℝ) / (φ n + 1)) • d)) Filter.atTop (nhds (dot2 (unitDir θ₀) p)) := by
      have h_t : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / (φ n + 1)) Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun n : ℕ => (φ n : ℝ) + 1) Filter.atTop Filter.atTop := by
          refine Filter.tendsto_atTop_add_const_right Filter.atTop 1 ?_
          exact (Filter.tendsto_atTop_atTop.mpr fun b : ℝ =>
            ⟨⌈b⌉₊, fun n hn => le_trans (Nat.le_ceil b) (by exact_mod_cast hn)⟩).comp hφmono.tendsto_atTop
        exact tendsto_const_nhds.div_atTop hnat
      have hc1 : Continuous (fun α : ℝ => dot2 (unitDir α) p) := by
        unfold dot2 unitDir; simp; fun_prop
      have hc2 : Continuous (fun α : ℝ => dot2 (unitDir α) d) := by
        unfold dot2 unitDir; simp; fun_prop
      have hsum := ((hc1.tendsto θ₀).comp hφlim).add (h_t.mul ((hc2.tendsto θ₀).comp hφlim))
      simpa only [Function.comp_apply, dot2_add_right, dot2_smul_right, zero_mul, add_zero] using hsum
    exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun n => hθle (φ n) x hx)
  have hd_ge : 0 ≤ dot2 (unitDir θ₀) d := by
    have hc : Continuous (fun α : ℝ => dot2 (unitDir α) d) := by
      unfold dot2 unitDir; simp; fun_prop
    exact ge_of_tendsto ((hc.tendsto θ₀).comp hφlim) (Filter.Eventually.of_forall fun n => hθd (φ n))
  linarith [hneg θ₀ hmem]

/-! ### Part 4: Normal cones and clean angles when `0 ∈ interior K` -/

private lemma dot2_pos_of_mem_normalCone {K : Set (Fin 2 → ℝ)} (h0 : (0 : Fin 2 → ℝ) ∈ interior K)
    {p : Fin 2 → ℝ} {θ : ℝ} (hθ : θ ∈ normalCone K p) :
    0 < dot2 (unitDir θ) p := by
  rw [mem_interior_iff_mem_nhds, Metric.mem_nhds_iff] at h0
  obtain ⟨r, hr, hball⟩ := h0
  let y : Fin 2 → ℝ := (r / 2) • unitDir θ
  have hy : y ∈ K := by
    apply hball
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    have hnorm : ‖unitDir θ‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]
      intro i
      fin_cases i
      · simpa [unitDir] using Real.abs_cos_le_one θ
      · simpa [unitDir] using Real.abs_sin_le_one θ
    nlinarith
  have hle := hθ y hy
  rw [show y = (r / 2) • unitDir θ from rfl, dot2_smul_right, dot2_unitDir_self, mul_one] at hle
  linarith

private lemma not_add_pi_mem_normalCone {K : Set (Fin 2 → ℝ)} (h0 : (0 : Fin 2 → ℝ) ∈ interior K)
    {p : Fin 2 → ℝ} {θ : ℝ} (hθ : θ ∈ normalCone K p) :
    θ + Real.pi ∉ normalCone K p := by
  intro hpi
  have h1 := dot2_pos_of_mem_normalCone h0 hθ
  have h2 := dot2_pos_of_mem_normalCone h0 hpi
  have hneg : dot2 (unitDir (θ + Real.pi)) p = -dot2 (unitDir θ) p := by
    rw [unitDir_add_pi]
    simp only [dot2, Pi.neg_apply]
    ring
  linarith

private lemma normalCone_convex_lt_pi {K : Set (Fin 2 → ℝ)} {p : Fin 2 → ℝ}
    {a b θ : ℝ} (ha : a ∈ normalCone K p) (hb : b ∈ normalCone K p)
    (hab0 : 0 < b - a) (habpi : b - a < Real.pi) (hθa : a ≤ θ) (hθb : θ ≤ b) :
    θ ∈ normalCone K p := by
  intro x hx
  have hsin_pos : 0 < Real.sin (b - a) := Real.sin_pos_of_pos_of_lt_pi hab0 habpi
  have hsin1 : 0 ≤ Real.sin (b - θ) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsin2 : 0 ≤ Real.sin (θ - a) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hid : ∀ z : Fin 2 → ℝ,
      Real.sin (b - a) * dot2 (unitDir θ) z =
        Real.sin (b - θ) * dot2 (unitDir a) z + Real.sin (θ - a) * dot2 (unitDir b) z := by
    intro z
    simp only [dot2, unitDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.sin_sub]
    ring
  have hle : Real.sin (b - a) * dot2 (unitDir θ) x ≤ Real.sin (b - a) * dot2 (unitDir θ) p := by
    rw [hid x, hid p]
    exact add_le_add (mul_le_mul_of_nonneg_left (ha x hx) hsin1)
      (mul_le_mul_of_nonneg_left (hb x hx) hsin2)
  exact le_of_mul_le_mul_left hle hsin_pos

private lemma normalCone_isClosed (K : Set (Fin 2 → ℝ)) (p : Fin 2 → ℝ) :
    IsClosed (normalCone K p) := by
  have heq : normalCone K p = ⋂ x ∈ K, {θ : ℝ | dot2 (unitDir θ) x ≤ dot2 (unitDir θ) p} := by
    ext θ; simp [normalCone]
  rw [heq]
  refine isClosed_biInter fun x _ => isClosed_le ?_ ?_
  · unfold dot2 unitDir; simp; fun_prop
  · unfold dot2 unitDir; simp; fun_prop

private lemma openNormal_isOpen (K : Set (Fin 2 → ℝ)) (p : Fin 2 → ℝ) :
    IsOpen (openNormal K p) := by
  rw [Metric.isOpen_iff]
  rintro θ ⟨a, b, ha, hb, hpi, hna, hnb⟩
  refine ⟨min (θ - a) (b - θ), lt_min (by linarith) (by linarith), ?_⟩
  intro α hα
  rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hα
  have h1 : α - θ < b - θ := lt_of_lt_of_le hα.2 (min_le_right _ _)
  have h2 : -(θ - a) < α - θ := lt_of_le_of_lt (neg_le_neg (min_le_left _ _)) hα.1
  exact ⟨a, b, by linarith, by linarith, hpi, hna, hnb⟩

private lemma openNormal_subset_normalCone (K : Set (Fin 2 → ℝ)) (p : Fin 2 → ℝ) :
    openNormal K p ⊆ normalCone K p := by
  rintro θ ⟨a, b, ha, hb, hpi, hna, hnb⟩
  exact normalCone_convex_lt_pi hna hnb (by linarith) hpi ha.le hb.le

private lemma openNormal_disjoint {K : Set (Fin 2 → ℝ)} {p q : Fin 2 → ℝ}
    (hp : p ∈ K) (hq : q ∈ K) (hne : p ≠ q) :
    Disjoint (openNormal K p) (openNormal K q) := by
  rw [Set.disjoint_left]
  rintro θ ⟨a₁, b₁, ha₁, hb₁, hpi₁, hna₁, hnb₁⟩ ⟨a₂, b₂, ha₂, hb₂, hpi₂, hna₂, hnb₂⟩
  let a := max a₁ a₂
  let b := min b₁ b₂
  have hab0 : 0 < b - a := by
    have : a < θ := max_lt ha₁ ha₂
    have : θ < b := lt_min hb₁ hb₂
    linarith
  have habpi : b - a < Real.pi := by
    have : a₁ ≤ a := le_max_left _ _
    have : b ≤ b₁ := min_le_left _ _
    linarith
  have hap : a ∈ normalCone K p :=
    normalCone_convex_lt_pi hna₁ hnb₁ (by linarith) hpi₁ (le_max_left _ _) (by linarith [max_lt ha₁ ha₂])
  have hbp : b ∈ normalCone K p :=
    normalCone_convex_lt_pi hna₁ hnb₁ (by linarith) hpi₁ (by linarith [lt_min hb₁ hb₂]) (min_le_left _ _)
  have haq : a ∈ normalCone K q :=
    normalCone_convex_lt_pi hna₂ hnb₂ (by linarith) hpi₂ (le_max_right _ _) (by linarith [max_lt ha₁ ha₂])
  have hbq : b ∈ normalCone K q :=
    normalCone_convex_lt_pi hna₂ hnb₂ (by linarith) hpi₂ (by linarith [lt_min hb₁ hb₂]) (min_le_right _ _)
  have hda : dot2 (unitDir a) p = dot2 (unitDir a) q := le_antisymm (haq p hp) (hap q hq)
  have hdb : dot2 (unitDir b) p = dot2 (unitDir b) q := le_antisymm (hbq p hp) (hbp q hq)
  have hsin : Real.sin (b - a) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi hab0 habpi).ne'
  simp only [dot2, unitDir, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hda hdb
  have h0 : Real.sin (b - a) * (p 0 - q 0) = 0 := by
    rw [Real.sin_sub]
    linear_combination Real.sin b * hda - Real.sin a * hdb
  have h1 : Real.sin (b - a) * (p 1 - q 1) = 0 := by
    rw [Real.sin_sub]
    linear_combination -Real.cos b * hda + Real.cos a * hdb
  have hp0 : p 0 = q 0 := sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hsin)
  have hp1 : p 1 = q 1 := sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hsin)
  apply hne
  ext i; fin_cases i
  · exact hp0
  · exact hp1

private lemma normalCone_periodic {K : Set (Fin 2 → ℝ)} {p : Fin 2 → ℝ} (θ : ℝ) (m : ℤ) :
    θ + m * (2 * Real.pi) ∈ normalCone K p ↔ θ ∈ normalCone K p := by
  simp only [normalCone, Set.mem_ofPred_eq, unitDir_add_two_pi_mul]

private lemma openNormal_periodic {K : Set (Fin 2 → ℝ)} {p : Fin 2 → ℝ} (θ : ℝ) (m : ℤ) :
    θ + m * (2 * Real.pi) ∈ openNormal K p ↔ θ ∈ openNormal K p := by
  constructor
  · rintro ⟨a, b, ha, hb, hpi, hna, hnb⟩
    refine ⟨a - m * (2 * Real.pi), b - m * (2 * Real.pi), by linarith, by linarith, by linarith, ?_, ?_⟩
    · have : a - m * (2 * Real.pi) = a + (-m : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [this, normalCone_periodic]; exact hna
    · have : b - m * (2 * Real.pi) = b + (-m : ℤ) * (2 * Real.pi) := by push_cast; ring
      rw [this, normalCone_periodic]; exact hnb
  · rintro ⟨a, b, ha, hb, hpi, hna, hnb⟩
    refine ⟨a + m * (2 * Real.pi), b + m * (2 * Real.pi), by linarith, by linarith, by linarith, ?_, ?_⟩
    · rwa [normalCone_periodic]
    · rwa [normalCone_periodic]

private lemma interval_contained_in_single_openNormal {K : Set (Fin 2 → ℝ)}
    {a b : ℝ} (hab : a < b) (hsub : Set.Ioo a b ⊆ ⋃ p ∈ K, openNormal K p) :
    ∃ p ∈ K, Set.Icc a b ⊆ normalCone K p := by
  have hmid : (a + b) / 2 ∈ Set.Ioo a b := ⟨by linarith, by linarith⟩
  obtain ⟨p, hpK, hpmid⟩ := Set.mem_iUnion₂.1 (hsub hmid)
  refine ⟨p, hpK, ?_⟩
  let V₁ : Set ℝ := openNormal K p
  let V₂ : Set ℝ := ⋃ q ∈ K \ {p}, openNormal K q
  have hV1 : IsOpen V₁ := openNormal_isOpen K p
  have hV2 : IsOpen V₂ := isOpen_biUnion fun q _ => openNormal_isOpen K q
  have hcov : Set.Ioo a b ⊆ V₁ ∪ V₂ := by
    intro θ hθ
    obtain ⟨q, hqK, hq⟩ := Set.mem_iUnion₂.1 (hsub hθ)
    by_cases hqp : q = p
    · exact Or.inl (show θ ∈ openNormal K p by rwa [← hqp])
    · exact Or.inr (Set.mem_iUnion₂.2 ⟨q, ⟨hqK, hqp⟩, hq⟩)
  have hdisj : Set.Ioo a b ∩ (V₁ ∩ V₂) = ∅ := by
    ext θ
    simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false, not_and]
    intro _ h1 h2
    obtain ⟨q, ⟨hqK, hqp⟩, hq⟩ := Set.mem_iUnion₂.1 h2
    exact Set.disjoint_left.1 (openNormal_disjoint hpK hqK (Ne.symm hqp)) h1 hq
  have hne1 : (Set.Ioo a b ∩ V₁).Nonempty := ⟨(a + b) / 2, hmid, hpmid⟩
  have hIoo_sub : Set.Ioo a b ⊆ V₁ := by
    intro θ hθ
    rcases hcov hθ with h1 | h2
    · exact h1
    · exfalso
      have hne2 : (Set.Ioo a b ∩ V₂).Nonempty := ⟨θ, hθ, h2⟩
      have hconn := isPreconnected_Ioo (a := a) (b := b) V₁ V₂ hV1 hV2 hcov hne1 hne2
      obtain ⟨w, hw, hw1, hw2⟩ := hconn
      have : w ∈ (∅ : Set ℝ) := hdisj ▸ ⟨hw, hw1, hw2⟩
      exact this
  have hsub_cone : Set.Ioo a b ⊆ normalCone K p :=
    hIoo_sub.trans (openNormal_subset_normalCone K p)
  have hcl := (normalCone_isClosed K p).closure_subset_iff.mpr hsub_cone
  rwa [closure_Ioo hab.ne] at hcl

private lemma exists_clean_in_Ioo_pi {K : Set (Fin 2 → ℝ)} (h0 : (0 : Fin 2 → ℝ) ∈ interior K)
    (a : ℝ) : ∃ ψ ∈ Set.Ioo a (a + Real.pi), ψ ∉ ⋃ p ∈ K, openNormal K p := by
  by_contra hnot
  push Not at hnot
  obtain ⟨p, _, hIcc⟩ := interval_contained_in_single_openNormal (by linarith [Real.pi_pos]) hnot
  have ha : a ∈ normalCone K p := hIcc ⟨le_rfl, by linarith [Real.pi_pos]⟩
  have hapi : a + Real.pi ∈ normalCone K p := hIcc ⟨by linarith [Real.pi_pos], le_rfl⟩
  exact not_add_pi_mem_normalCone h0 ha hapi

/-! ### Part 5: Three clean angles give 3-illumination; failure forces a parallelogram -/

private lemma shift_into_Ico (x base : ℝ) :
    ∃ m : ℤ, x + m * (2 * Real.pi) ∈ Set.Ico base (base + 2 * Real.pi) := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(x - base) / (2 * Real.pi)⌋
  refine ⟨-k, ?_⟩
  have h1 : (k : ℝ) ≤ (x - base) / (2 * Real.pi) := Int.floor_le _
  have h2 : (x - base) / (2 * Real.pi) < (k : ℝ) + 1 := Int.lt_floor_add_one _
  have h1' := (le_div_iff₀ h2pi).mp h1
  have h2' := (div_lt_iff₀ h2pi).mp h2
  push_cast
  exact ⟨by linarith, by linarith⟩

private lemma normalCone_in_clean_arc {K : Set (Fin 2 → ℝ)} (h0 : (0 : Fin 2 → ℝ) ∈ interior K)
    {p : Fin 2 → ℝ} (hp : p ∈ K)
    {a b : ℝ} (ha : a ∉ ⋃ q ∈ K, openNormal K q) (hb : b ∉ ⋃ q ∈ K, openNormal K q)
    {θ₀ : ℝ} (hθ₀ : θ₀ ∈ normalCone K p) (hθ₀a : a < θ₀) (hθ₀b : θ₀ < b) :
    ∀ θ ∈ normalCone K p, ∃ m : ℤ, θ + m * (2 * Real.pi) ∈ Set.Icc a b := by
  intro θ hθ
  obtain ⟨m, hm⟩ := shift_into_Ico θ (θ₀ - Real.pi)
  have hθ' : θ + m * (2 * Real.pi) ∈ normalCone K p := (normalCone_periodic θ m).2 hθ
  set α := θ + m * (2 * Real.pi)
  have hne_lo : α ≠ θ₀ - Real.pi := by
    intro heq
    have h1 : θ₀ - Real.pi + Real.pi ∈ normalCone K p := by simpa using hθ₀
    exact not_add_pi_mem_normalCone h0 (heq ▸ hθ') h1
  have hlo : θ₀ - Real.pi < α := lt_of_le_of_ne hm.1 (Ne.symm hne_lo)
  have hhi : α < θ₀ + Real.pi := by linarith [hm.2]
  refine ⟨m, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    apply ha
    exact Set.mem_iUnion₂.2 ⟨p, hp, α, θ₀, hlt, hθ₀a, by linarith, hθ', hθ₀⟩
  · by_contra hgt
    push Not at hgt
    apply hb
    exact Set.mem_iUnion₂.2 ⟨p, hp, θ₀, α, hθ₀b, hgt, by linarith, hθ₀, hθ'⟩

private lemma coveredBy_three_of_three_clean {K : Set (Fin 2 → ℝ)} (hcomp : IsCompact K)
    (hK : Convex ℝ K) (h0 : (0 : Fin 2 → ℝ) ∈ interior K)
    {ψ₁ ψ₂ ψ₃ : ℝ}
    (h1 : ψ₁ ∉ ⋃ q ∈ K, openNormal K q)
    (h2 : ψ₂ ∉ ⋃ q ∈ K, openNormal K q)
    (h3 : ψ₃ ∉ ⋃ q ∈ K, openNormal K q)
    (_h12 : ψ₁ < ψ₂) (_h23 : ψ₂ < ψ₃) (_h31 : ψ₃ < ψ₁ + 2 * Real.pi)
    (g12 : ψ₂ - ψ₁ < Real.pi) (g23 : ψ₃ - ψ₂ < Real.pi) (g31 : ψ₁ + 2 * Real.pi - ψ₃ < Real.pi) :
    CoveredBy K 3 := by
  have h1' : ψ₁ + 2 * Real.pi ∉ ⋃ q ∈ K, openNormal K q := by
    intro hmem
    obtain ⟨q, hqK, hq⟩ := Set.mem_iUnion₂.1 hmem
    have hq' : ψ₁ + (1 : ℤ) * (2 * Real.pi) ∈ openNormal K q := by simpa using hq
    exact h1 (Set.mem_iUnion₂.2 ⟨q, hqK, (openNormal_periodic ψ₁ 1).1 hq'⟩)
  let u : Fin 3 → ℝ := ![(ψ₁ + ψ₂) / 2, (ψ₂ + ψ₃) / 2, (ψ₃ + (ψ₁ + 2 * Real.pi)) / 2]
  let d : Fin 3 → Fin 2 → ℝ := fun i => -unitDir (u i)
  refine coveredBy_of_illumination hcomp hK ⟨0, interior_subset h0⟩ 3 d ?_
  intro p hp
  have hneg_of_arc : ∀ (i : Fin 3) (a b : ℝ), u i = (a + b) / 2 → b - a < Real.pi →
      (∀ θ ∈ normalCone K p, ∃ m : ℤ, θ + m * (2 * Real.pi) ∈ Set.Icc a b) →
      ∃ t : ℝ, 0 < t ∧ p + t • d i ∈ interior K := by
    intro i a b hui hgap harc
    refine illuminates_of_normalCone_neg hK ⟨0, h0⟩ hp ?_
    intro θ hθ
    obtain ⟨m, hm1, hm2⟩ := harc θ hθ
    rw [show d i = -unitDir (u i) from rfl, dot2_neg_right, neg_lt_zero,
      ← unitDir_add_two_pi_mul θ m, dot2_unitDir_unitDir]
    apply Real.cos_pos_of_mem_Ioo
    rw [hui]
    exact ⟨by linarith, by linarith⟩
  by_cases c1 : ∃ θ₀ ∈ normalCone K p, θ₀ ∈ Set.Ioo ψ₁ ψ₂
  · obtain ⟨θ₀, hθ₀, hlo, hhi⟩ := c1
    exact ⟨0, hneg_of_arc 0 ψ₁ ψ₂ rfl g12 (normalCone_in_clean_arc h0 hp h1 h2 hθ₀ hlo hhi)⟩
  by_cases c2 : ∃ θ₀ ∈ normalCone K p, θ₀ ∈ Set.Ioo ψ₂ ψ₃
  · obtain ⟨θ₀, hθ₀, hlo, hhi⟩ := c2
    exact ⟨1, hneg_of_arc 1 ψ₂ ψ₃ rfl g23 (normalCone_in_clean_arc h0 hp h2 h3 hθ₀ hlo hhi)⟩
  by_cases c3 : ∃ θ₀ ∈ normalCone K p, θ₀ ∈ Set.Ioo ψ₃ (ψ₁ + 2 * Real.pi)
  · obtain ⟨θ₀, hθ₀, hlo, hhi⟩ := c3
    exact ⟨2, hneg_of_arc 2 ψ₃ (ψ₁ + 2 * Real.pi) rfl g31
      (normalCone_in_clean_arc h0 hp h3 h1' hθ₀ hlo hhi)⟩
  push Not at c1 c2 c3
  have hfinite : ∀ θ ∈ normalCone K p, ∃ m : ℤ,
      θ + m * (2 * Real.pi) = ψ₁ ∨ θ + m * (2 * Real.pi) = ψ₂ ∨ θ + m * (2 * Real.pi) = ψ₃ := by
    intro θ hθ
    obtain ⟨m, hm1, hm2⟩ := shift_into_Ico θ ψ₁
    have hθ' : θ + m * (2 * Real.pi) ∈ normalCone K p := (normalCone_periodic θ m).2 hθ
    set α := θ + m * (2 * Real.pi)
    refine ⟨m, ?_⟩
    by_cases hα1 : α = ψ₁
    · exact Or.inl hα1
    by_cases hα2 : α = ψ₂
    · exact Or.inr (Or.inl hα2)
    by_cases hα3 : α = ψ₃
    · exact Or.inr (Or.inr hα3)
    exfalso
    rcases lt_or_gt_of_ne hα2 with hlt2 | hgt2
    · exact c1 α hθ' ⟨lt_of_le_of_ne hm1 (Ne.symm hα1), hlt2⟩
    · rcases lt_or_gt_of_ne hα3 with hlt3 | hgt3
      · exact c2 α hθ' ⟨hgt2, hlt3⟩
      · exact c3 α hθ' ⟨hgt3, hm2⟩
  have h12_not : ¬ (ψ₁ ∈ normalCone K p ∧ ψ₂ ∈ normalCone K p) := by
    rintro ⟨hp1, hp2⟩
    exact c1 ((ψ₁ + ψ₂) / 2)
      (normalCone_convex_lt_pi hp1 hp2 (by linarith) g12 (by linarith) (by linarith))
      ⟨by linarith, by linarith⟩
  have h23_not : ¬ (ψ₂ ∈ normalCone K p ∧ ψ₃ ∈ normalCone K p) := by
    rintro ⟨hp2, hp3⟩
    exact c2 ((ψ₂ + ψ₃) / 2)
      (normalCone_convex_lt_pi hp2 hp3 (by linarith) g23 (by linarith) (by linarith))
      ⟨by linarith, by linarith⟩
  have h31_not : ¬ (ψ₃ ∈ normalCone K p ∧ ψ₁ ∈ normalCone K p) := by
    rintro ⟨hp3, hp1⟩
    have hp1' : ψ₁ + 2 * Real.pi ∈ normalCone K p := by
      simpa using (normalCone_periodic ψ₁ 1).2 hp1
    exact c3 ((ψ₃ + (ψ₁ + 2 * Real.pi)) / 2)
      (normalCone_convex_lt_pi hp3 hp1' (by linarith) g31 (by linarith) (by linarith))
      ⟨by linarith, by linarith⟩
  by_cases hhas3 : ψ₃ ∈ normalCone K p
  · refine ⟨2, hneg_of_arc 2 ψ₃ (ψ₁ + 2 * Real.pi) rfl g31 ?_⟩
    intro θ hθ
    obtain ⟨m, hm | hm | hm⟩ := hfinite θ hθ
    · exact absurd ⟨hhas3, hm ▸ (normalCone_periodic θ m).2 hθ⟩ h31_not
    · exact absurd ⟨hm ▸ (normalCone_periodic θ m).2 hθ, hhas3⟩ h23_not
    · exact ⟨m, by linarith, by linarith⟩
  · refine ⟨0, hneg_of_arc 0 ψ₁ ψ₂ rfl g12 ?_⟩
    intro θ hθ
    obtain ⟨m, hm | hm | hm⟩ := hfinite θ hθ
    · exact ⟨m, by linarith, by linarith⟩
    · exact ⟨m, by linarith, by linarith⟩
    · exact absurd (hm ▸ (normalCone_periodic θ m).2 hθ) hhas3

private lemma isParallelepiped_of_four_corners {K : Set (Fin 2 → ℝ)} (hK : Convex ℝ K)
    (h0 : (0 : Fin 2 → ℝ) ∈ interior K) {ψ s : ℝ} (hs1 : ψ < s) (hs2 : s < ψ + Real.pi)
    {p₁ p₂ p₃ p₄ : Fin 2 → ℝ} (hp1 : p₁ ∈ K) (hp2 : p₂ ∈ K) (hp3 : p₃ ∈ K) (hp4 : p₄ ∈ K)
    (h1a : ψ ∈ normalCone K p₁) (h1b : s ∈ normalCone K p₁)
    (h2a : s ∈ normalCone K p₂) (h2b : ψ + Real.pi ∈ normalCone K p₂)
    (h3a : ψ + Real.pi ∈ normalCone K p₃) (h3b : s + Real.pi ∈ normalCone K p₃)
    (h4a : s + Real.pi ∈ normalCone K p₄) (h4b : ψ ∈ normalCone K p₄) :
    IsParallelepiped K := by
  let M₁ : ℝ := dot2 (unitDir ψ) p₁
  let m₁ : ℝ := dot2 (unitDir ψ) p₂
  let M₂ : ℝ := dot2 (unitDir s) p₁
  let m₂ : ℝ := dot2 (unitDir s) p₃
  have hneg_dot : ∀ (α : ℝ) (x : Fin 2 → ℝ), dot2 (unitDir (α + Real.pi)) x = -dot2 (unitDir α) x := by
    intro α x
    rw [unitDir_add_pi]
    simp only [dot2, Pi.neg_apply]; ring
  have hM1_pos : 0 < M₁ := dot2_pos_of_mem_normalCone h0 h1a
  have hm1_neg : m₁ < 0 := by
    have := dot2_pos_of_mem_normalCone h0 h2b
    rw [hneg_dot] at this
    linarith
  have hM2_pos : 0 < M₂ := dot2_pos_of_mem_normalCone h0 h1b
  have hm2_neg : m₂ < 0 := by
    have := dot2_pos_of_mem_normalCone h0 h3b
    rw [hneg_dot] at this
    linarith
  have hM1_sub : 0 < M₁ - m₁ := by linarith
  have hM2_sub : 0 < M₂ - m₂ := by linarith
  have hle1 : ∀ x ∈ K, m₁ ≤ dot2 (unitDir ψ) x ∧ dot2 (unitDir ψ) x ≤ M₁ := by
    intro x hx
    refine ⟨?_, h1a x hx⟩
    have := h2b x hx
    rw [hneg_dot, hneg_dot] at this
    linarith
  have hle2 : ∀ x ∈ K, m₂ ≤ dot2 (unitDir s) x ∧ dot2 (unitDir s) x ≤ M₂ := by
    intro x hx
    refine ⟨?_, h1b x hx⟩
    have := h3b x hx
    rw [hneg_dot, hneg_dot] at this
    linarith
  have hp1_coords : dot2 (unitDir ψ) p₁ = M₁ ∧ dot2 (unitDir s) p₁ = M₂ := ⟨rfl, rfl⟩
  have hp2_coords : dot2 (unitDir ψ) p₂ = m₁ ∧ dot2 (unitDir s) p₂ = M₂ :=
    ⟨rfl, le_antisymm (h1b p₂ hp2) (h2a p₁ hp1)⟩
  have hp3_coords : dot2 (unitDir ψ) p₃ = m₁ ∧ dot2 (unitDir s) p₃ = m₂ := by
    refine ⟨le_antisymm ?_ (hle1 p₃ hp3).1, rfl⟩
    have := h3a p₂ hp2
    rw [hneg_dot, hneg_dot] at this
    linarith
  have hp4_coords : dot2 (unitDir ψ) p₄ = M₁ ∧ dot2 (unitDir s) p₄ = m₂ := by
    refine ⟨le_antisymm (h1a p₄ hp4) (h4b p₁ hp1), le_antisymm ?_ (hle2 p₄ hp4).1⟩
    have := h4a p₃ hp3
    rw [hneg_dot, hneg_dot] at this
    linarith
  let L : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun x => ![dot2 (unitDir ψ) x, dot2 (unitDir s) x]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp [dot2_add_right]
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp [dot2_smul_right] }
  have hsin : Real.sin (s - ψ) ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)).ne'
  let Linv : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y =>
        ![(Real.sin s * y 0 - Real.sin ψ * y 1) / Real.sin (s - ψ),
          (-Real.cos s * y 0 + Real.cos ψ * y 1) / Real.sin (s - ψ)]
      map_add' := fun x y => by
        ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by
        ext i; fin_cases i <;> simp <;> ring }
  let eL : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    LinearEquiv.ofLinearMap L Linv
      (by
        apply LinearMap.ext; intro y; ext i
        fin_cases i <;> simp [L, Linv, dot2, unitDir] <;> field_simp [hsin] <;> rw [Real.sin_sub] <;> ring)
      (by
        apply LinearMap.ext; intro x; ext i
        fin_cases i <;> simp [L, Linv, dot2, unitDir] <;> field_simp [hsin] <;> rw [Real.sin_sub] <;> ring)
  let scale : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) :=
    { toFun := fun y => ![(M₁ - m₁) * y 0, (M₂ - m₂) * y 1]
      invFun := fun y => ![y 0 / (M₁ - m₁), y 1 / (M₂ - m₂)]
      map_add' := fun x y => by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun c x => by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun y => by
        ext i; fin_cases i
        · simp [mul_div_cancel_left₀ _ hM1_sub.ne']
        · simp [mul_div_cancel_left₀ _ hM2_sub.ne']
      right_inv := fun y => by
        ext i; fin_cases i
        · simp [mul_div_cancel₀ _ hM1_sub.ne']
        · simp [mul_div_cancel₀ _ hM2_sub.ne'] }
  let aff : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) :=
    (scale.toAffineEquiv.trans (AffineEquiv.constVAdd ℝ (Fin 2 → ℝ) ![m₁, m₂])).trans
      eL.symm.toAffineEquiv
  refine ⟨aff, ?_⟩
  ext x
  constructor
  · intro hx
    have hx1 := hle1 x hx
    have hx2 := hle2 x hx
    refine ⟨![(dot2 (unitDir ψ) x - m₁) / (M₁ - m₁),
      (dot2 (unitDir s) x - m₂) / (M₂ - m₂)], ?_, ?_⟩
    · intro i
      fin_cases i
      · exact ⟨div_nonneg (by linarith [hx1.1]) hM1_sub.le, (div_le_one hM1_sub).mpr (by linarith [hx1.2])⟩
      · exact ⟨div_nonneg (by linarith [hx2.1]) hM2_sub.le, (div_le_one hM2_sub).mpr (by linarith [hx2.2])⟩
    · apply eL.injective
      change eL (eL.symm _) = eL x
      rw [eL.apply_symm_apply]
      ext i
      fin_cases i
      · simp [eL, L, scale, vadd_eq_add]; field_simp [hM1_sub.ne']; ring
      · simp [eL, L, scale, vadd_eq_add]; field_simp [hM2_sub.ne']; ring
  · rintro ⟨y, hy, rfl⟩
    have hy0 := hy 0
    have hy1 := hy 1
    let a : ℝ := y 0
    let b : ℝ := y 1
    let q_bot : Fin 2 → ℝ := (1 - a) • p₃ + a • p₄
    let q_top : Fin 2 → ℝ := (1 - a) • p₂ + a • p₁
    let q : Fin 2 → ℝ := (1 - b) • q_bot + b • q_top
    have hq_bot : q_bot ∈ K := hK hp3 hp4 (by linarith [hy0.2]) hy0.1 (by ring)
    have hq_top : q_top ∈ K := hK hp2 hp1 (by linarith [hy0.2]) hy0.1 (by ring)
    have hqK : q ∈ K := hK hq_bot hq_top (by linarith [hy1.2]) hy1.1 (by ring)
    have hq_eq : q = aff y := by
      apply eL.injective
      change eL q = eL (eL.symm _)
      rw [eL.apply_symm_apply]
      ext i
      fin_cases i
      · simp [eL, L, scale, vadd_eq_add, q, q_bot, q_top,
          hp1_coords.1, hp2_coords.1, hp3_coords.1, hp4_coords.1, a, b]
        ring
      · simp [eL, L, scale, vadd_eq_add, q, q_bot, q_top,
          hp1_coords.2, hp2_coords.2, hp3_coords.2, hp4_coords.2, a, b]
        ring
    rwa [← hq_eq]

private lemma coveredBy_three_or_parallelepiped {K : Set (Fin 2 → ℝ)}
    (hcomp : IsCompact K) (hK : Convex ℝ K) (h0 : (0 : Fin 2 → ℝ) ∈ interior K) :
    CoveredBy K 3 ∨ IsParallelepiped K := by
  let U : Set ℝ := ⋃ p ∈ K, openNormal K p
  have hUopen : IsOpen U := isOpen_biUnion fun p _ => openNormal_isOpen K p
  have hCclosed : IsClosed Uᶜ := hUopen.isClosed_compl
  have hUper : ∀ θ : ℝ, ∀ m : ℤ, θ + m * (2 * Real.pi) ∈ U ↔ θ ∈ U := by
    intro θ m
    simp only [U, Set.mem_iUnion, exists_prop]
    exact ⟨fun ⟨p, hp, h⟩ => ⟨p, hp, (openNormal_periodic θ m).1 h⟩,
      fun ⟨p, hp, h⟩ => ⟨p, hp, (openNormal_periodic θ m).2 h⟩⟩
  by_cases hgood : ∃ ψ₁ ψ₂ ψ₃ : ℝ, ψ₁ ∉ U ∧ ψ₂ ∉ U ∧ ψ₃ ∉ U ∧
      ψ₁ < ψ₂ ∧ ψ₂ < ψ₃ ∧ ψ₃ < ψ₁ + 2 * Real.pi ∧
      ψ₂ - ψ₁ < Real.pi ∧ ψ₃ - ψ₂ < Real.pi ∧ ψ₁ + 2 * Real.pi - ψ₃ < Real.pi
  · obtain ⟨ψ₁, ψ₂, ψ₃, h1, h2, h3, h12, h23, h31, g12, g23, g31⟩ := hgood
    exact Or.inl (coveredBy_three_of_three_clean hcomp hK h0 h1 h2 h3 h12 h23 h31 g12 g23 g31)
  · right
    obtain ⟨ψ₁, _, hψ₁C⟩ := exists_clean_in_Ioo_pi h0 0
    obtain ⟨ψ₂, hψ₂I, hψ₂C⟩ := exists_clean_in_Ioo_pi h0 ψ₁
    obtain ⟨ψ₃, hψ₃I, hψ₃C⟩ := exists_clean_in_Ioo_pi h0 (ψ₁ + Real.pi)
    have hgap_ge : ∀ a ∈ Uᶜ ∩ Set.Ioo ψ₁ (ψ₁ + Real.pi),
        ∀ b ∈ Uᶜ ∩ Set.Ioo (ψ₁ + Real.pi) (ψ₁ + 2 * Real.pi), Real.pi ≤ b - a := by
      intro a ⟨haC, ha1, ha2⟩ b ⟨hbC, hb1, hb2⟩
      by_contra hlt
      push Not at hlt
      exact hgood ⟨ψ₁, a, b, hψ₁C, haC, hbC, ha1, by linarith, hb2, by linarith, hlt, by linarith⟩
    let A : Set ℝ := Uᶜ ∩ Set.Ioo ψ₁ (ψ₁ + Real.pi)
    let B : Set ℝ := Uᶜ ∩ Set.Ioo (ψ₁ + Real.pi) (ψ₁ + 2 * Real.pi)
    have hAne : A.Nonempty := ⟨ψ₂, hψ₂C, hψ₂I⟩
    have hBne : B.Nonempty := ⟨ψ₃, hψ₃C, hψ₃I.1, by linarith [hψ₃I.2]⟩
    have hAbdd : BddAbove A := ⟨ψ₁ + Real.pi, fun x hx => hx.2.2.le⟩
    have hBbdd : BddBelow B := ⟨ψ₁ + Real.pi, fun x hx => hx.2.1.le⟩
    let s : ℝ := sSup A
    let t : ℝ := sInf B
    have hs_ge : ψ₂ ≤ s := le_csSup hAbdd ⟨hψ₂C, hψ₂I⟩
    have hs_le : s ≤ ψ₁ + Real.pi := csSup_le hAne (fun x hx => hx.2.2.le)
    have ht_ge : ψ₁ + Real.pi ≤ t := le_csInf hBne (fun x hx => hx.2.1.le)
    have ht_le : t ≤ ψ₃ := csInf_le hBbdd ⟨hψ₃C, hψ₃I.1, by linarith [hψ₃I.2]⟩
    have hts : Real.pi ≤ t - s := by
      have h1 : ∀ a ∈ A, a + Real.pi ≤ t := fun a ha =>
        le_csInf hBne (fun b hb => by linarith [hgap_ge a ha b hb])
      have h2 : s ≤ t - Real.pi := csSup_le hAne (fun a ha => by linarith [h1 a ha])
      linarith
    have hs_lt : s < ψ₁ + Real.pi := by linarith [hψ₃I.2]
    have ht_gt : ψ₁ + Real.pi < t := by linarith [hψ₂I.1]
    have hs_gt : ψ₁ < s := lt_of_lt_of_le hψ₂I.1 hs_ge
    have ht_lt : t < ψ₁ + 2 * Real.pi := lt_of_le_of_lt ht_le (by linarith [hψ₃I.2])
    have hsC : s ∉ U :=
      hCclosed.closure_subset_iff.mpr Set.inter_subset_left (csSup_mem_closure hAne hAbdd)
    have htC : t ∉ U :=
      hCclosed.closure_subset_iff.mpr Set.inter_subset_left (csInf_mem_closure hBne hBbdd)
    have hpiC : ψ₁ + Real.pi ∉ U := by
      intro hpiU
      have hsub : Set.Ioo s (s + Real.pi) ⊆ U := by
        intro θ hθ
        by_contra hθC
        rcases lt_trichotomy θ (ψ₁ + Real.pi) with hlt | heq | hgt
        · have : θ ≤ s := le_csSup hAbdd ⟨hθC, by linarith [hθ.1], hlt⟩
          linarith [hθ.1]
        · exact hθC (heq ▸ hpiU)
        · have : t ≤ θ := csInf_le hBbdd ⟨hθC, hgt, by linarith [hθ.2]⟩
          linarith [hθ.2]
      obtain ⟨ψ, hψI, hψC⟩ := exists_clean_in_Ioo_pi h0 s
      exact hψC (hsub hψI)
    have hts_eq : t = s + Real.pi := by
      by_contra hne
      have hgt : s + Real.pi < t := lt_of_le_of_ne (by linarith) (Ne.symm hne)
      exact hgood ⟨s, ψ₁ + Real.pi, t, hsC, hpiC, htC, hs_lt, ht_gt, by linarith,
        by linarith, by linarith, by linarith⟩
    have hI1 : Set.Ioo ψ₁ s ⊆ U := by
      intro a ha
      by_contra haC
      exact hgood ⟨a, ψ₁ + Real.pi, t, haC, hpiC, htC, by linarith [ha.2], ht_gt,
        by linarith [ha.1], by linarith [ha.1], by linarith, by linarith [ha.2]⟩
    have hI2 : Set.Ioo s (ψ₁ + Real.pi) ⊆ U := by
      intro a ha
      by_contra haC
      have : a ≤ s := le_csSup hAbdd ⟨haC, by linarith [ha.1], ha.2⟩
      linarith [ha.1]
    have hI3 : Set.Ioo (ψ₁ + Real.pi) (s + Real.pi) ⊆ U := by
      intro b hb
      by_contra hbC
      have : t ≤ b := csInf_le hBbdd ⟨hbC, hb.1, by linarith [hb.2]⟩
      linarith [hb.2]
    have hI4 : Set.Ioo (s + Real.pi) (ψ₁ + 2 * Real.pi) ⊆ U := by
      intro b hb
      by_contra hbC
      exact hgood ⟨s, ψ₁ + Real.pi, b, hsC, hpiC, hbC, hs_lt, by linarith [hb.1],
        by linarith [hb.2], by linarith, by linarith [hb.2], by linarith [hb.1]⟩
    obtain ⟨p₁, hp1, hC1⟩ := interval_contained_in_single_openNormal hs_gt hI1
    obtain ⟨p₂, hp2, hC2⟩ := interval_contained_in_single_openNormal hs_lt hI2
    obtain ⟨p₃, hp3, hC3⟩ := interval_contained_in_single_openNormal (by linarith) hI3
    obtain ⟨p₄, hp4, hC4⟩ := interval_contained_in_single_openNormal (by linarith) hI4
    have h4b : ψ₁ ∈ normalCone K p₄ := by
      have hmem : ψ₁ + 2 * Real.pi ∈ normalCone K p₄ := hC4 ⟨by linarith, le_rfl⟩
      have hmem' : ψ₁ + (1 : ℤ) * (2 * Real.pi) ∈ normalCone K p₄ := by simpa using hmem
      exact (normalCone_periodic ψ₁ 1).1 hmem'
    exact isParallelepiped_of_four_corners hK h0 hs_gt hs_lt hp1 hp2 hp3 hp4
      (hC1 ⟨le_rfl, hs_gt.le⟩) (hC1 ⟨hs_gt.le, le_rfl⟩)
      (hC2 ⟨le_rfl, hs_lt.le⟩) (hC2 ⟨hs_lt.le, le_rfl⟩)
      (hC3 ⟨le_rfl, by linarith⟩) (hC3 ⟨by linarith, le_rfl⟩)
      (hC4 ⟨le_rfl, by linarith⟩) h4b

theorem OMA.solution : OMA.R_wp_hadwiger_conjecture_R1.H1 := by
  intro K hcomp hconv hint
  obtain ⟨o, ho⟩ := hint
  let T : (Fin 2 → ℝ) ≃ᵃ[ℝ] (Fin 2 → ℝ) := AffineEquiv.constVAdd ℝ (Fin 2 → ℝ) (-o)
  let K' : Set (Fin 2 → ℝ) := T '' K
  have hTfun : (T : (Fin 2 → ℝ) → (Fin 2 → ℝ)) = (Homeomorph.addLeft (-o)) := by
    ext x i; simp [T, vadd_eq_add]
  have hcomp' : IsCompact K' := hcomp.image (hTfun ▸ (Homeomorph.addLeft (-o)).continuous)
  have hconv' : Convex ℝ K' := hconv.affine_image T.toAffineMap
  have h0' : (0 : Fin 2 → ℝ) ∈ interior K' := by
    have heq : interior K' = T '' interior K := by
      rw [show K' = (Homeomorph.addLeft (-o)) '' K by rw [← hTfun],
        (Homeomorph.addLeft (-o)).image_interior K |>.symm, hTfun]
    rw [heq]
    refine ⟨o, ho, ?_⟩
    simp [T, vadd_eq_add]
  have hmain := coveredBy_three_or_parallelepiped hcomp' hconv' h0'
  rw [coveredBy_affine_iff T, isParallelepiped_affine_iff T] at hmain
  have hpar_iff : IsParallelepiped K → CoveredBy K 4 ∧ ¬ CoveredBy K 3 := by
    rintro ⟨f, rfl⟩
    rw [coveredBy_affine_iff f, coveredBy_affine_iff f]
    exact ⟨unitSquare_coveredBy_four, unitSquare_not_coveredBy_three⟩
  change CoveredBy K 4 ∧ (¬ CoveredBy K 3 ↔ IsParallelepiped K)
  rcases hmain with h3 | hpar
  · refine ⟨coveredBy_mono_three_four h3, ⟨fun hn => absurd h3 hn, fun hp => absurd h3 (hpar_iff hp).2⟩⟩
  · exact ⟨(hpar_iff hpar).1, ⟨fun _ => hpar, fun _ => (hpar_iff hpar).2⟩⟩
