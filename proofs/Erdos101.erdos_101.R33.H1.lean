import OMAReductions.R_Erdos101_erdos_101_R33

/-!
# Proof of `Erdos101.erdos_101.R33.H1`: Barycentric simplex coordinates and normalized Menelaus duality

We prove `OMA.R_Erdos101_erdos_101_R33.H1`: given a finite planar point set `S : Finset ℝ²` with
`5 ≤ S.card` and no five collinear points (`NonCollinearFor 5 (S : Set ℝ²)`), together with a finite
family `B` of four-point lines in `S`, there exist a non-collinear basis triangle
`(v₀, v₁, v₂) ∈ S³`, unique affine barycentric coordinates `(w₀, w₁, w₂)` with
`w₀ p + w₁ p + w₂ p = 1` and `w₀ p * v₀ + w₁ p * v₁ + w₂ p * v₂ = p`, and canonical nonzero
Menelaus coordinates `(β L, γ L)` on `B_trans = {L ∈ B | v₀ ∉ L ∧ v₁ ∉ L ∧ v₂ ∉ L}` satisfying
`p ∈ L ↔ w₀ p + β L * w₁ p + γ L * w₂ p = 0`.

## Proof outline
1. Characterize membership `p ∈ line[ℝ, a, b]` for `a ≠ b` in `ℝ²` by vanishing of the 2D signed
   area determinant `det2 a b p = (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)`.
2. Pick a 5-element subset `T ⊆ S`. By `NonCollinearFor 5`, `T` is not collinear; selecting distinct
   `v₀, v₁ ∈ T` and a third point `v₂ ∈ T \ line[ℝ, v₀, v₁]` gives `Δ = det2 v₀ v₁ v₂ ≠ 0`.
3. Define `(w₀, w₁, w₂)` explicitly by 2D Cramer's rule with denominator `Δ`. All barycentric
   reconstruction and vertex-evaluation identities follow directly by `field_simp [hΔ]; ring`.
4. For each `L ∈ B_trans`, pick distinct points `a, b ∈ S ∩ L` so `L = line[ℝ, a, b]`. Expressing
   the affine functional `det2 a b p` as `w₀ p * det2 a b v₀ + w₁ p * det2 a b v₁ + w₂ p * det2 a b v₂`
   and dividing by `det2 a b v₀ ≠ 0` gives `β L = det2 a b v₁ / det2 a b v₀ ≠ 0` and
   `γ L = det2 a b v₂ / det2 a b v₀ ≠ 0` with `p ∈ L ↔ w₀ p + β L * w₁ p + γ L * w₂ p = 0`.
-/

namespace Erdos101BarycentricMenelaus

open EuclideanGeometry
open scoped Classical Finset

/-- Twice the signed area of triangle `(a, b, p)` in `ℝ²`. -/
noncomputable def det2 (a b p : ℝ²) : ℝ :=
  (b 0 - a 0) * (p 1 - a 1) - (b 1 - a 1) * (p 0 - a 0)

/-- Line membership in `ℝ²` in terms of affine parameter `t : ℝ`. -/
lemma mem_line_iff_exists_param {a b p : ℝ²} :
    p ∈ line[ℝ, a, b] ↔ ∃ t : ℝ, p = t • (b - a) + a := by
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  simp only [AffineMap.lineMap_apply, vsub_eq_sub, vadd_eq_add]
  exact ⟨fun ⟨t, ht⟩ => ⟨t, ht.symm⟩, fun ⟨t, ht⟩ => ⟨t, ht.symm⟩⟩

/-- For distinct points `a ≠ b` in `ℝ²`, `p ∈ line[ℝ, a, b]` iff `det2 a b p = 0`. -/
lemma mem_line_iff_det2_eq_zero {a b p : ℝ²} (hab : a ≠ b) :
    p ∈ line[ℝ, a, b] ↔ det2 a b p = 0 := by
  rw [mem_line_iff_exists_param]
  constructor
  · rintro ⟨t, rfl⟩
    simp only [det2, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    ring
  · intro hdet
    dsimp only [det2] at hdet
    by_cases hx : b 0 - a 0 ≠ 0
    · refine ⟨(p 0 - a 0) / (b 0 - a 0), ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        field_simp [hx]
        ring
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        field_simp [hx]
        linarith
    · push Not at hx
      have hy : b 1 - a 1 ≠ 0 := by
        intro hy0
        apply hab
        ext i
        fin_cases i
        · simp only [Fin.zero_eta, Fin.isValue]
          linarith
        · simp only [Fin.mk_one, Fin.isValue]
          linarith
      refine ⟨(p 1 - a 1) / (b 1 - a 1), ?_⟩
      ext i
      fin_cases i
      · simp only [Fin.zero_eta, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        field_simp [hy]
        linarith
      · simp only [Fin.mk_one, Fin.isValue, PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
          smul_eq_mul]
        field_simp [hy]
        ring

/-- Extract a non-collinear reference triangle `(v₀, v₁, v₂) ∈ S³` from a five-free set with
at least five points. -/
lemma exists_noncollinear_triangle {S : Finset ℝ²} (hS5 : 5 ≤ S.card)
    (hnc : NonCollinearFor 5 (S : Set ℝ²)) :
    ∃ v₀ v₁ v₂ : ℝ², v₀ ∈ S ∧ v₁ ∈ S ∧ v₂ ∈ S ∧ v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₁ ≠ v₂ ∧
      det2 v₀ v₁ v₂ ≠ 0 := by
  obtain ⟨T, hTS, hTcard⟩ := Finset.exists_subset_card_eq hS5
  have hTnc : ¬ Collinear ℝ (T : Set ℝ²) := by
    apply hnc (T : Set ℝ²) (Finset.coe_subset.mpr hTS) T.finite_toSet
    rw [Set.ncard_coe_finset, hTcard]
  have hT_gt1 : 1 < T.card := by omega
  obtain ⟨v₀, hv₀T, v₁, hv₁T, hne01⟩ := Finset.one_lt_card.mp hT_gt1
  have hex_v₂ : ∃ v₂ ∈ T, v₂ ∉ line[ℝ, v₀, v₁] := by
    by_contra! hall
    apply hTnc
    rw [collinear_iff_exists_forall_eq_smul_vadd]
    refine ⟨v₀, v₁ - v₀, fun p hp => ?_⟩
    obtain ⟨t, ht⟩ := mem_line_iff_exists_param.mp (hall p hp)
    exact ⟨t, by simpa [vadd_eq_add] using ht⟩
  obtain ⟨v₂, hv₂T, hv₂_nmem⟩ := hex_v₂
  have hne02 : v₀ ≠ v₂ := by
    rintro rfl
    exact hv₂_nmem (left_mem_affineSpan_pair ℝ v₀ v₁)
  have hne12 : v₁ ≠ v₂ := by
    rintro rfl
    exact hv₂_nmem (right_mem_affineSpan_pair ℝ v₀ v₁)
  have hdet_ne : det2 v₀ v₁ v₂ ≠ 0 := by
    intro h0
    exact hv₂_nmem ((mem_line_iff_det2_eq_zero hne01).mpr h0)
  exact ⟨v₀, v₁, v₂, hTS hv₀T, hTS hv₁T, hTS hv₂T, hne01, hne02, hne12, hdet_ne⟩

/-- Affine linearity of `det2 a b` with respect to barycentric coordinates. -/
lemma det2_barycentric (a b v₀ v₁ v₂ p : ℝ²) {c₀ c₁ c₂ : ℝ}
    (hsum : c₀ + c₁ + c₂ = 1)
    (hx : c₀ * v₀ 0 + c₁ * v₁ 0 + c₂ * v₂ 0 = p 0)
    (hy : c₀ * v₀ 1 + c₁ * v₁ 1 + c₂ * v₂ 1 = p 1) :
    det2 a b p = c₀ * det2 a b v₀ + c₁ * det2 a b v₁ + c₂ * det2 a b v₂ := by
  dsimp only [det2]
  have hx' : p 0 - a 0 = c₀ * (v₀ 0 - a 0) + c₁ * (v₁ 0 - a 0) + c₂ * (v₂ 0 - a 0) := by
    calc
      p 0 - a 0 = (c₀ * v₀ 0 + c₁ * v₁ 0 + c₂ * v₂ 0) - (c₀ + c₁ + c₂) * a 0 := by
        rw [hx, hsum, one_mul]
      _ = c₀ * (v₀ 0 - a 0) + c₁ * (v₁ 0 - a 0) + c₂ * (v₂ 0 - a 0) := by ring
  have hy' : p 1 - a 1 = c₀ * (v₀ 1 - a 1) + c₁ * (v₁ 1 - a 1) + c₂ * (v₂ 1 - a 1) := by
    calc
      p 1 - a 1 = (c₀ * v₀ 1 + c₁ * v₁ 1 + c₂ * v₂ 1) - (c₀ + c₁ + c₂) * a 1 := by
        rw [hy, hsum, one_mul]
      _ = c₀ * (v₀ 1 - a 1) + c₁ * (v₁ 1 - a 1) + c₂ * (v₂ 1 - a 1) := by ring
  rw [hx', hy']
  ring

/-- Existence of canonical normalized Menelaus coordinates `(βL, γL)` for a vertex-avoiding
four-point line `L`. -/
lemma exists_menelaus_pair {S : Finset ℝ²} {v₀ v₁ v₂ : ℝ²} {w₀ w₁ w₂ : ℝ² → ℝ}
    (hbary : ∀ p : ℝ², w₀ p + w₁ p + w₂ p = 1 ∧
      w₀ p * v₀ 0 + w₁ p * v₁ 0 + w₂ p * v₂ 0 = p 0 ∧
      w₀ p * v₀ 1 + w₁ p * v₁ 1 + w₂ p * v₂ 1 = p 1)
    {L : AffineSubspace ℝ ℝ²} (hL : L ∈ linesWithPointsFor 4 (S : Set ℝ²))
    (hv₀ : v₀ ∉ L) (hv₁ : v₁ ∉ L) (hv₂ : v₂ ∉ L) :
    ∃ coeff : ℝ × ℝ, coeff.1 ≠ 0 ∧ coeff.2 ≠ 0 ∧
      ∀ p : ℝ², p ∈ L ↔ w₀ p + coeff.1 * w₁ p + coeff.2 * w₂ p = 0 := by
  have hcard4 : (S.filter (fun p => p ∈ L)).card = 4 :=
    OMA.R_Erdos101_erdos_101_R33.four_points hL
  have hgt1 : 1 < (S.filter (fun p => p ∈ L)).card := by omega
  obtain ⟨a, haF, b, hbF, hab⟩ := Finset.one_lt_card.mp hgt1
  have hLeq : line[ℝ, a, b] = L :=
    OMA.R_Erdos101_erdos_101_R33.line_through hL
      (Finset.mem_filter.mp haF).2 (Finset.mem_filter.mp hbF).2 hab
  have hd₀ : det2 a b v₀ ≠ 0 := by
    intro h0
    exact hv₀ (hLeq ▸ (mem_line_iff_det2_eq_zero hab).mpr h0)
  have hd₁ : det2 a b v₁ ≠ 0 := by
    intro h0
    exact hv₁ (hLeq ▸ (mem_line_iff_det2_eq_zero hab).mpr h0)
  have hd₂ : det2 a b v₂ ≠ 0 := by
    intro h0
    exact hv₂ (hLeq ▸ (mem_line_iff_det2_eq_zero hab).mpr h0)
  refine ⟨(det2 a b v₁ / det2 a b v₀, det2 a b v₂ / det2 a b v₀),
    div_ne_zero hd₁ hd₀, div_ne_zero hd₂ hd₀, ?_⟩
  intro p
  rw [← hLeq, mem_line_iff_det2_eq_zero hab]
  obtain ⟨hsum, hx, hy⟩ := hbary p
  have hlin : det2 a b p =
      w₀ p * det2 a b v₀ + w₁ p * det2 a b v₁ + w₂ p * det2 a b v₂ :=
    det2_barycentric a b v₀ v₁ v₂ p hsum hx hy
  have hdiv :
      w₀ p + (det2 a b v₁ / det2 a b v₀) * w₁ p + (det2 a b v₂ / det2 a b v₀) * w₂ p =
        det2 a b p / det2 a b v₀ := by
    rw [hlin]
    field_simp [hd₀]
  rw [hdiv, div_eq_zero_iff]
  exact ⟨fun h => Or.inl h, fun h => h.resolve_right hd₀⟩

/-- Main proof of `OMA.R_Erdos101_erdos_101_R33.H1`. -/
theorem main_proof : OMA.R_Erdos101_erdos_101_R33.H1 := by
  intro S B hS5 hnc hB
  obtain ⟨v₀, v₁, v₂, hv₀S, hv₁S, hv₂S, hne01, hne02, hne12, hΔ⟩ :=
    exists_noncollinear_triangle hS5 hnc
  let Δ : ℝ := det2 v₀ v₁ v₂
  have hΔ' : Δ ≠ 0 := hΔ
  let w₁ : ℝ² → ℝ := fun p =>
    ((p 0 - v₀ 0) * (v₂ 1 - v₀ 1) - (p 1 - v₀ 1) * (v₂ 0 - v₀ 0)) / Δ
  let w₂ : ℝ² → ℝ := fun p =>
    ((v₁ 0 - v₀ 0) * (p 1 - v₀ 1) - (v₁ 1 - v₀ 1) * (p 0 - v₀ 0)) / Δ
  let w₀ : ℝ² → ℝ := fun p => 1 - w₁ p - w₂ p
  have hbary : ∀ p : ℝ², w₀ p + w₁ p + w₂ p = 1 ∧
      w₀ p * v₀ 0 + w₁ p * v₁ 0 + w₂ p * v₂ 0 = p 0 ∧
      w₀ p * v₀ 1 + w₁ p * v₁ 1 + w₂ p * v₂ 1 = p 1 := by
    intro p
    refine ⟨by dsimp only [w₀]; ring, ?_, ?_⟩
    · dsimp only [w₀, w₁, w₂]
      field_simp [hΔ']
      dsimp only [Δ, det2]
      ring
    · dsimp only [w₀, w₁, w₂]
      field_simp [hΔ']
      dsimp only [Δ, det2]
      ring
  have hw₀v₀ : w₀ v₀ = 1 := by dsimp only [w₀, w₁, w₂]; field_simp [hΔ']; ring
  have hw₁v₀ : w₁ v₀ = 0 := by dsimp only [w₁]; field_simp [hΔ']; ring
  have hw₂v₀ : w₂ v₀ = 0 := by dsimp only [w₂]; field_simp [hΔ']; ring
  have hw₀v₁ : w₀ v₁ = 0 := by dsimp only [w₀, w₁, w₂]; field_simp [hΔ']; dsimp only [Δ, det2]; ring
  have hw₁v₁ : w₁ v₁ = 1 := by dsimp only [w₁]; field_simp [hΔ']; dsimp only [Δ, det2]
  have hw₂v₁ : w₂ v₁ = 0 := by dsimp only [w₂]; field_simp [hΔ']; ring
  have hw₀v₂ : w₀ v₂ = 0 := by dsimp only [w₀, w₁, w₂]; field_simp [hΔ']; dsimp only [Δ, det2]; ring
  have hw₁v₂ : w₁ v₂ = 0 := by dsimp only [w₁]; field_simp [hΔ']; ring
  have hw₂v₂ : w₂ v₂ = 1 := by dsimp only [w₂]; field_simp [hΔ']; dsimp only [Δ, det2]
  let B_trans : Finset (AffineSubspace ℝ ℝ²) :=
    B.filter (fun L => v₀ ∉ L ∧ v₁ ∉ L ∧ v₂ ∉ L)
  have hMenEx : ∀ L ∈ B_trans, ∃ coeff : ℝ × ℝ, coeff.1 ≠ 0 ∧ coeff.2 ≠ 0 ∧
      ∀ p : ℝ², p ∈ L ↔ w₀ p + coeff.1 * w₁ p + coeff.2 * w₂ p = 0 := by
    intro L hL
    obtain ⟨hLB, hv₀L, hv₁L, hv₂L⟩ := Finset.mem_filter.mp hL
    exact exists_menelaus_pair hbary (hB L hLB) hv₀L hv₁L hv₂L
  let β : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : L ∈ B_trans then (hMenEx L h).choose.1 else 0
  let γ : AffineSubspace ℝ ℝ² → ℝ := fun L =>
    if h : L ∈ B_trans then (hMenEx L h).choose.2 else 0
  refine ⟨v₀, v₁, v₂, w₀, w₁, w₂, B_trans, β, γ,
    hv₀S, hv₁S, hv₂S, hne01, hne02, hne12, hbary,
    hw₀v₀, hw₁v₀, hw₂v₀, hw₀v₁, hw₁v₁, hw₂v₁, hw₀v₂, hw₁v₂, hw₂v₂, rfl, ?_⟩
  intro L hL
  dsimp only [β, γ]
  rw [dif_pos hL, dif_pos hL]
  exact (hMenEx L hL).choose_spec

end Erdos101BarycentricMenelaus

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R33.H1 :=
  Erdos101BarycentricMenelaus.main_proof
