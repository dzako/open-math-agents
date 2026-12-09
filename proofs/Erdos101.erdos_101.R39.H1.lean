import OMAReductions.R_Erdos101_erdos_101_R39

/-!
# Step Erdos101.erdos_101.R39.H1

Chasles's signed-area cross-ratio law: central perspectivity from a point `o` bridges two lines
`line[ℝ, u, v]` and `line[ℝ, u', v']` and preserves the four-point affine cross-ratio
`((r₂ - r₀) * (r₃ - r₁)) * ((s₂ - s₁) * (s₃ - s₀)) = ((r₂ - r₁) * (r₃ - r₀)) * ((s₂ - s₀) * (s₃ - s₁))`
(the Möbius algebra `cr_ratio_alg`, fed by the perspective equations `cr(qᵢ - o, pᵢ - o) = 0`).

Moreover, every four-point line `L ∈ B` carries an induced ordering `S ∩ L = {q₀, q₁, q₂, q₃}`
with `q₁`, `q₂` strictly between `q₀` and `q₃`, whose intrinsic cross-ratio
`χ L = t₂ * (1 - t₁) / (t₂ - t₁) > 1` controls all external ray-area determinants:
`cr(q₂ - o, q₀ - o) * cr(q₃ - o, q₁ - o) = χ L * (cr(q₂ - o, q₁ - o) * cr(q₃ - o, q₀ - o))`.
The generic ordering functional `p ↦ p 0 + c * p 1` is injective on `S`.
-/

namespace OMA.Erdos101R39

open scoped Classical Finset BigOperators EuclideanGeometry

open EuclideanGeometry

noncomputable section

/-- Signed area / cross product in `ℝ²`. -/
def cr (a b : ℝ²) : ℝ := a 0 * b 1 - a 1 * b 0

lemma cr_neg_swap (a b : ℝ²) : cr a b = - cr b a := by
  simp only [cr]; ring

lemma lineMap_coord (a b : ℝ²) (r : ℝ) (i : Fin 2) :
    (AffineMap.lineMap a b r) i = r * (b i - a i) + a i := by
  rw [AffineMap.lineMap_apply, vadd_eq_add, vsub_eq_sub]
  simp [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply]

lemma cr_lineMap_right (o a b : ℝ²) (s : ℝ) :
    cr (AffineMap.lineMap a b s - o) (b - a) = cr (a - o) (b - a) := by
  simp only [cr, PiLp.sub_apply, lineMap_coord]
  ring

lemma cr_lineMap_from (o p : ℝ²) (t : ℝ) (w : ℝ²) :
    cr (AffineMap.lineMap o p t - o) w = t * cr (p - o) w := by
  simp only [cr, PiLp.sub_apply, lineMap_coord]
  ring

lemma cr_sub_lineMap (w o u v : ℝ²) (r : ℝ) :
    cr w (AffineMap.lineMap u v r - o) = cr w (u - o) + cr w (v - u) * r := by
  simp only [cr, PiLp.sub_apply, lineMap_coord]
  ring

lemma cr_zero_of_mem_line {o p q : ℝ²} (h : q ∈ line[ℝ, o, p]) :
    cr (q - o) (p - o) = 0 := by
  obtain ⟨t, ht⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp h
  rw [← ht]
  simp only [cr, PiLp.sub_apply, lineMap_coord]
  ring

lemma cr_expand (o u v u' v' : ℝ²) (r s : ℝ) :
    cr (AffineMap.lineMap u' v' s - o) (AffineMap.lineMap u v r - o) =
      cr (u' - o) (u - o) + cr (u' - o) (v - u) * r
        + cr (v' - u') (u - o) * s + cr (v' - u') (v - u) * r * s := by
  simp only [cr, PiLp.sub_apply, lineMap_coord]
  ring

/-- If `o` is not on the line through `a` and `b` (`a ≠ b`), then `a - o` is not parallel to
`b - a`. -/
lemma cr_ne_zero_of_not_mem_line {o a b : ℝ²} (hab : a ≠ b)
    (h : o ∉ line[ℝ, a, b]) : cr (a - o) (b - a) ≠ 0 := by
  intro hz
  apply h
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
  have hw : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hz' : (a 0 - o 0) * (b 1 - a 1) - (a 1 - o 1) * (b 0 - a 0) = 0 := by
    simpa [cr, PiLp.sub_apply] using hz
  by_cases h0 : b 0 - a 0 = 0
  · have h1 : b 1 - a 1 ≠ 0 := by
      intro hh
      apply hw
      ext i
      fin_cases i <;> simp [h0, hh]
    refine ⟨(o 1 - a 1) / (b 1 - a 1), ?_⟩
    ext i
    fin_cases i
    · simp only [lineMap_coord, Fin.zero_eta]
      rw [h0, mul_zero, zero_add]
      have hz'' : (a 0 - o 0) * (b 1 - a 1) = (a 1 - o 1) * (b 0 - a 0) := by linarith [hz']
      rw [h0, mul_zero] at hz''
      have hzero : a 0 - o 0 = 0 := by
        rcases mul_eq_zero.mp hz'' with hh | hh
        · exact hh
        · exact absurd hh h1
      linarith
    · simp only [lineMap_coord, Fin.mk_one]
      rw [div_mul_cancel₀ _ h1]
      ring
  · refine ⟨(o 0 - a 0) / (b 0 - a 0), ?_⟩
    ext i
    fin_cases i
    · simp only [lineMap_coord, Fin.zero_eta]
      rw [div_mul_cancel₀ _ h0]
      ring
    · simp only [lineMap_coord, Fin.mk_one]
      have key : (o 0 - a 0) * (b 1 - a 1) = (o 1 - a 1) * (b 0 - a 0) := by
        nlinarith [hz']
      field_simp
      nlinarith [key]

/-- The denominator `C + D * r` never vanishes in the perspectivity configuration. -/
lemma den_ne_zero {o u v u' v' : ℝ²} {r s : ℝ}
    (ho' : o ∉ line[ℝ, u', v']) (hu'v' : u' ≠ v')
    (h : AffineMap.lineMap u' v' s ∈ line[ℝ, o, AffineMap.lineMap u v r]) :
    cr (v' - u') (v - u) * r + cr (v' - u') (u - o) ≠ 0 := by
  intro hz
  have hzw : cr (v' - u') (AffineMap.lineMap u v r - o) = 0 := by
    rw [cr_sub_lineMap]
    linarith
  have hz' : cr (AffineMap.lineMap u v r - o) (v' - u') = 0 := by
    rw [cr_neg_swap, hzw, neg_zero]
  obtain ⟨t, ht⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp h
  have eq1 : cr (AffineMap.lineMap u' v' s - o) (v' - u') = cr (u' - o) (v' - u') :=
    cr_lineMap_right o u' v' s
  have eq2 : cr (AffineMap.lineMap u' v' s - o) (v' - u') = 0 := by
    rw [← ht, cr_lineMap_from]
    rw [hz', mul_zero]
  have hzero : cr (u' - o) (v' - u') = 0 := by rw [← eq1, eq2]
  exact (cr_ne_zero_of_not_mem_line hu'v' ho') hzero

lemma mobius_diff (A B C D x y : ℝ) (hx : D * x + C ≠ 0) (hy : D * y + C ≠ 0) :
    (- (A + B * x) / (D * x + C)) - (- (A + B * y) / (D * y + C))
      = ((A * D - B * C) * (x - y)) / ((D * x + C) * (D * y + C)) := by
  have hx' : x * D + C ≠ 0 := by simpa [mul_comm] using hx
  have hy' : y * D + C ≠ 0 := by simpa [mul_comm] using hy
  field_simp
  ring

/-- Möbius / cross-ratio algebra: four points on a projectivity preserve the cross-ratio. -/
lemma cr_ratio_alg (A B C D r₀ r₁ r₂ r₃ s₀ s₁ s₂ s₃ : ℝ)
    (e₀ : A + B * r₀ + C * s₀ + D * r₀ * s₀ = 0)
    (e₁ : A + B * r₁ + C * s₁ + D * r₁ * s₁ = 0)
    (e₂ : A + B * r₂ + C * s₂ + D * r₂ * s₂ = 0)
    (e₃ : A + B * r₃ + C * s₃ + D * r₃ * s₃ = 0)
    (h₀ : D * r₀ + C ≠ 0) (h₁ : D * r₁ + C ≠ 0)
    (h₂ : D * r₂ + C ≠ 0) (h₃ : D * r₃ + C ≠ 0) :
    ((r₂ - r₀) * (r₃ - r₁)) * ((s₂ - s₁) * (s₃ - s₀)) =
      ((r₂ - r₁) * (r₃ - r₀)) * ((s₂ - s₀) * (s₃ - s₁)) := by
  have h₀' : r₀ * D + C ≠ 0 := by simpa [mul_comm] using h₀
  have h₁' : r₁ * D + C ≠ 0 := by simpa [mul_comm] using h₁
  have h₂' : r₂ * D + C ≠ 0 := by simpa [mul_comm] using h₂
  have h₃' : r₃ * D + C ≠ 0 := by simpa [mul_comm] using h₃
  have hs₀ : s₀ = - (A + B * r₀) / (D * r₀ + C) := by
    rw [eq_div_iff h₀]; nlinarith [e₀]
  have hs₁ : s₁ = - (A + B * r₁) / (D * r₁ + C) := by
    rw [eq_div_iff h₁]; nlinarith [e₁]
  have hs₂ : s₂ = - (A + B * r₂) / (D * r₂ + C) := by
    rw [eq_div_iff h₂]; nlinarith [e₂]
  have hs₃ : s₃ = - (A + B * r₃) / (D * r₃ + C) := by
    rw [eq_div_iff h₃]; nlinarith [e₃]
  have d21 : s₂ - s₁ = ((A * D - B * C) * (r₂ - r₁)) / ((D * r₂ + C) * (D * r₁ + C)) := by
    rw [hs₂, hs₁]; exact mobius_diff A B C D r₂ r₁ h₂ h₁
  have d30 : s₃ - s₀ = ((A * D - B * C) * (r₃ - r₀)) / ((D * r₃ + C) * (D * r₀ + C)) := by
    rw [hs₃, hs₀]; exact mobius_diff A B C D r₃ r₀ h₃ h₀
  have d20 : s₂ - s₀ = ((A * D - B * C) * (r₂ - r₀)) / ((D * r₂ + C) * (D * r₀ + C)) := by
    rw [hs₂, hs₀]; exact mobius_diff A B C D r₂ r₀ h₂ h₀
  have d31 : s₃ - s₁ = ((A * D - B * C) * (r₃ - r₁)) / ((D * r₃ + C) * (D * r₁ + C)) := by
    rw [hs₃, hs₁]; exact mobius_diff A B C D r₃ r₁ h₃ h₁
  have e21 : (s₂ - s₁) * ((D * r₂ + C) * (D * r₁ + C)) = (A * D - B * C) * (r₂ - r₁) := by
    rw [d21]; field_simp
  have e30 : (s₃ - s₀) * ((D * r₃ + C) * (D * r₀ + C)) = (A * D - B * C) * (r₃ - r₀) := by
    rw [d30]; field_simp
  have e20 : (s₂ - s₀) * ((D * r₂ + C) * (D * r₀ + C)) = (A * D - B * C) * (r₂ - r₀) := by
    rw [d20]; field_simp
  have e31 : (s₃ - s₁) * ((D * r₃ + C) * (D * r₁ + C)) = (A * D - B * C) * (r₃ - r₁) := by
    rw [d31]; field_simp
  set M := (D * r₀ + C) * (D * r₁ + C) * (D * r₂ + C) * (D * r₃ + C) with hM
  have hM0 : M ≠ 0 := by
    rw [hM]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero h₀ h₁) h₂) h₃
  refine mul_right_cancel₀ hM0 ?_
  have hL : ((r₂ - r₀) * (r₃ - r₁)) * ((s₂ - s₁) * (s₃ - s₀)) * M =
      (A * D - B * C) * (A * D - B * C)
        * ((r₂ - r₀) * (r₂ - r₁) * (r₃ - r₁) * (r₃ - r₀)) := by
    rw [hM]
    have hrearr : ((r₂ - r₀) * (r₃ - r₁)) * ((s₂ - s₁) * (s₃ - s₀)) *
        ((D * r₀ + C) * (D * r₁ + C) * (D * r₂ + C) * (D * r₃ + C))
      = ((r₂ - r₀) * (r₃ - r₁)) *
        (((s₂ - s₁) * ((D * r₂ + C) * (D * r₁ + C))) *
         ((s₃ - s₀) * ((D * r₃ + C) * (D * r₀ + C)))) := by ring
    rw [hrearr, e21, e30]
    ring
  have hR : ((r₂ - r₁) * (r₃ - r₀)) * ((s₂ - s₀) * (s₃ - s₁)) * M =
      (A * D - B * C) * (A * D - B * C)
        * ((r₂ - r₀) * (r₂ - r₁) * (r₃ - r₁) * (r₃ - r₀)) := by
    rw [hM]
    have hrearr : ((r₂ - r₁) * (r₃ - r₀)) * ((s₂ - s₀) * (s₃ - s₁)) *
        ((D * r₀ + C) * (D * r₁ + C) * (D * r₂ + C) * (D * r₃ + C))
      = ((r₂ - r₁) * (r₃ - r₀)) *
        (((s₂ - s₀) * ((D * r₂ + C) * (D * r₀ + C))) *
         ((s₃ - s₁) * ((D * r₃ + C) * (D * r₁ + C)))) := by ring
    rw [hrearr, e20, e31]
    ring
  rw [hL, hR]

/-- Part (1): projective cross-ratio invariance under central perspectivity. -/
lemma chasles (o u v u' v' p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ : ℝ²)
    (r₀ r₁ r₂ r₃ s₀ s₁ s₂ s₃ : ℝ)
    (huv : u ≠ v) (hu'v' : u' ≠ v')
    (ho : o ∉ line[ℝ, u, v]) (ho' : o ∉ line[ℝ, u', v'])
    (hp₀ : p₀ = AffineMap.lineMap u v r₀) (hp₁ : p₁ = AffineMap.lineMap u v r₁)
    (hp₂ : p₂ = AffineMap.lineMap u v r₂) (hp₃ : p₃ = AffineMap.lineMap u v r₃)
    (hq₀ : q₀ = AffineMap.lineMap u' v' s₀) (hq₁ : q₁ = AffineMap.lineMap u' v' s₁)
    (hq₂ : q₂ = AffineMap.lineMap u' v' s₂) (hq₃ : q₃ = AffineMap.lineMap u' v' s₃)
    (hq₀ne : q₀ ≠ o) (hq₁ne : q₁ ≠ o) (hq₂ne : q₂ ≠ o) (hq₃ne : q₃ ≠ o)
    (hl₀ : q₀ ∈ line[ℝ, o, p₀]) (hl₁ : q₁ ∈ line[ℝ, o, p₁])
    (hl₂ : q₂ ∈ line[ℝ, o, p₂]) (hl₃ : q₃ ∈ line[ℝ, o, p₃]) :
    ((r₂ - r₀) * (r₃ - r₁)) * ((s₂ - s₁) * (s₃ - s₀)) =
      ((r₂ - r₁) * (r₃ - r₀)) * ((s₂ - s₀) * (s₃ - s₁)) := by
  have e₀ : cr (u' - o) (u - o) + cr (u' - o) (v - u) * r₀
      + cr (v' - u') (u - o) * s₀ + cr (v' - u') (v - u) * r₀ * s₀ = 0 := by
    have h := cr_zero_of_mem_line (o := o) (p := p₀) (q := q₀) hl₀
    rw [hp₀, hq₀] at h
    rw [cr_expand] at h
    simpa using h
  have e₁ : cr (u' - o) (u - o) + cr (u' - o) (v - u) * r₁
      + cr (v' - u') (u - o) * s₁ + cr (v' - u') (v - u) * r₁ * s₁ = 0 := by
    have h := cr_zero_of_mem_line (o := o) (p := p₁) (q := q₁) hl₁
    rw [hp₁, hq₁] at h
    rw [cr_expand] at h
    simpa using h
  have e₂ : cr (u' - o) (u - o) + cr (u' - o) (v - u) * r₂
      + cr (v' - u') (u - o) * s₂ + cr (v' - u') (v - u) * r₂ * s₂ = 0 := by
    have h := cr_zero_of_mem_line (o := o) (p := p₂) (q := q₂) hl₂
    rw [hp₂, hq₂] at h
    rw [cr_expand] at h
    simpa using h
  have e₃ : cr (u' - o) (u - o) + cr (u' - o) (v - u) * r₃
      + cr (v' - u') (u - o) * s₃ + cr (v' - u') (v - u) * r₃ * s₃ = 0 := by
    have h := cr_zero_of_mem_line (o := o) (p := p₃) (q := q₃) hl₃
    rw [hp₃, hq₃] at h
    rw [cr_expand] at h
    simpa using h
  have d₀ : cr (v' - u') (v - u) * r₀ + cr (v' - u') (u - o) ≠ 0 :=
    den_ne_zero (s := s₀) ho' hu'v' (by simpa [hq₀, hp₀] using hl₀)
  have d₁ : cr (v' - u') (v - u) * r₁ + cr (v' - u') (u - o) ≠ 0 :=
    den_ne_zero (s := s₁) ho' hu'v' (by simpa [hq₁, hp₁] using hl₁)
  have d₂ : cr (v' - u') (v - u) * r₂ + cr (v' - u') (u - o) ≠ 0 :=
    den_ne_zero (s := s₂) ho' hu'v' (by simpa [hq₂, hp₂] using hl₂)
  have d₃ : cr (v' - u') (v - u) * r₃ + cr (v' - u') (u - o) ≠ 0 :=
    den_ne_zero (s := s₃) ho' hu'v' (by simpa [hq₃, hp₃] using hl₃)
  exact cr_ratio_alg _ _ _ _ _ _ _ _ _ _ _ _ e₀ e₁ e₂ e₃ d₀ d₁ d₂ d₃

/-- Linear functional used to order the four points of a line. -/
def fun_ (c : ℝ) (p : ℝ²) : ℝ := p 0 + c * p 1

/-- Values of `c` that would make the functional collide on two points of `S`. -/
def badSet (S : Finset ℝ²) : Finset ℝ :=
  (S.product S).filter (fun pq : ℝ² × ℝ² => pq.1 ≠ pq.2 ∧ pq.1 1 ≠ pq.2 1) |>.image
    (fun pq : ℝ² × ℝ² => -((pq.1 0 - pq.2 0) / (pq.1 1 - pq.2 1)))

/-- A value of `c` larger in absolute value than every bad value. -/
def goodC (S : Finset ℝ²) : ℝ := 1 + (badSet S).sum (fun t => |t|)

lemma abs_lt_goodC {S : Finset ℝ²} {t : ℝ} (ht : t ∈ badSet S) : |t| < goodC S := by
  have hle : |t| ≤ (badSet S).sum (fun u => |u|) :=
    Finset.single_le_sum (f := fun u => |u|) (fun i _ => abs_nonneg i) ht
  unfold goodC
  linarith

lemma fun_injOn (S : Finset ℝ²) :
    Set.InjOn (fun_ (goodC S)) (S : Set ℝ²) := by
  intro p hp q hq he
  by_contra hne
  have h1 : p 1 ≠ q 1 := by
    intro h
    apply hne
    have hp0 : p 0 + goodC S * p 1 = q 0 + goodC S * p 1 := by
      simpa [fun_, h] using he
    have h0 : p 0 = q 0 := by linarith
    ext i
    fin_cases i
    · exact h0
    · exact h
  have ht : -((p 0 - q 0) / (p 1 - q 1)) ∈ badSet S := by
    have hmem : (p, q) ∈ S.product S := Finset.mem_product.mpr ⟨hp, hq⟩
    have hpred : (p, q).1 ≠ (p, q).2 ∧ (p, q).1 1 ≠ (p, q).2 1 := ⟨hne, h1⟩
    have hfil : (p, q) ∈ (S.product S).filter
        (fun pq : ℝ² × ℝ² => pq.1 ≠ pq.2 ∧ pq.1 1 ≠ pq.2 1) :=
      Finset.mem_filter.mpr ⟨hmem, hpred⟩
    exact Finset.mem_image.mpr ⟨(p, q), hfil, rfl⟩
  have hlt : |(-((p 0 - q 0) / (p 1 - q 1)))| < goodC S := abs_lt_goodC ht
  have htc : -((p 0 - q 0) / (p 1 - q 1)) < goodC S := by
    have h2 : |((p 0 - q 0) / (p 1 - q 1))| < goodC S := by simpa using hlt
    exact lt_of_le_of_lt (neg_le_abs _) h2
  have hnec : goodC S - (-((p 0 - q 0) / (p 1 - q 1))) ≠ 0 := by linarith
  simp only [fun_] at he
  have heq : (p 0 - q 0) + goodC S * (p 1 - q 1) = 0 := by nlinarith [he]
  have hdiv : ((p 0 - q 0) / (p 1 - q 1)) * (p 1 - q 1) = p 0 - q 0 :=
    div_mul_cancel₀ _ (sub_ne_zero.mpr h1)
  have hmul : (goodC S - (-((p 0 - q 0) / (p 1 - q 1)))) * (p 1 - q 1) = 0 := by
    nlinarith [heq, hdiv]
  exact (mul_ne_zero hnec (sub_ne_zero.mpr h1)) hmul

lemma fun_lineMap (c : ℝ) (a b : ℝ²) (t : ℝ) :
    fun_ c (AffineMap.lineMap a b t) = (1 - t) * fun_ c a + t * fun_ c b := by
  simp only [fun_, lineMap_coord]
  ring

lemma line_four_cross {o a b p1 p2 : ℝ²} {t1 t2 : ℝ}
    (hab : a ≠ b) (ho : o ∉ line[ℝ, a, b])
    (hp1 : p1 = AffineMap.lineMap a b t1) (hp2 : p2 = AffineMap.lineMap a b t2)
    (h1 : 0 < t1) (h12 : t1 < t2) (h2 : t2 < 1) :
    cr (p2 - o) (p1 - o) * cr (b - o) (a - o) ≠ 0 ∧
      cr (p2 - o) (a - o) * cr (b - o) (p1 - o) =
        (t2 * (1 - t1) / (t2 - t1)) * (cr (p2 - o) (p1 - o) * cr (b - o) (a - o)) := by
  have hK : cr (a - o) (b - a) ≠ 0 := cr_ne_zero_of_not_mem_line hab ho
  have hne : t2 - t1 ≠ 0 := sub_ne_zero.mpr (ne_of_gt h12)
  have c10 : cr (p1 - o) (a - o) = (0 - t1) * cr (a - o) (b - a) := by
    rw [hp1]
    simp only [cr, PiLp.sub_apply, lineMap_coord]
    ring
  have c20 : cr (p2 - o) (a - o) = (0 - t2) * cr (a - o) (b - a) := by
    rw [hp2]
    simp only [cr, PiLp.sub_apply, lineMap_coord]
    ring
  have c21 : cr (p2 - o) (p1 - o) = (t1 - t2) * cr (a - o) (b - a) := by
    rw [hp2, hp1]
    simp only [cr, PiLp.sub_apply, lineMap_coord]
    ring
  have c30 : cr (b - o) (a - o) = (0 - 1) * cr (a - o) (b - a) := by
    simp only [cr, PiLp.sub_apply]
    ring
  have c31 : cr (b - o) (p1 - o) = (t1 - 1) * cr (a - o) (b - a) := by
    rw [hp1]
    simp only [cr, PiLp.sub_apply, lineMap_coord]
    ring
  constructor
  · rw [c21, c30]
    have hprod : (t1 - t2) * cr (a - o) (b - a) * ((0 - 1) * cr (a - o) (b - a))
        = (t2 - t1) * (cr (a - o) (b - a) * cr (a - o) (b - a)) := by ring
    rw [hprod]
    exact mul_ne_zero hne (mul_ne_zero hK hK)
  · rw [c20, c31, c21, c30]
    have hprod : (0 - t2) * cr (a - o) (b - a) * ((t1 - 1) * cr (a - o) (b - a))
        = (t2 * (1 - t1)) * (cr (a - o) (b - a) * cr (a - o) (b - a)) := by ring
    have hprod2 : (t1 - t2) * cr (a - o) (b - a) * ((0 - 1) * cr (a - o) (b - a))
        = (t2 - t1) * (cr (a - o) (b - a) * cr (a - o) (b - a)) := by ring
    rw [hprod, hprod2]
    field_simp

/-- Part (2): canonical cross-ratio spectrum on four-point lines. -/
lemma part2 : ∀ (S : Finset ℝ²) (B : Finset (AffineSubspace ℝ ℝ²)),
    (∀ L ∈ B, L ∈ linesWithPointsFor 4 (S : Set ℝ²)) →
    ∃ (q₀ q₁ q₂ q₃ : AffineSubspace ℝ ℝ² → ℝ²) (χ : AffineSubspace ℝ ℝ² → ℝ),
      ∀ L ∈ B,
        S.filter (fun p => p ∈ L) = {q₀ L, q₁ L, q₂ L, q₃ L} ∧
        1 < χ L ∧
        ∀ o : ℝ², o ∉ L →
          (((q₂ L) 0 - o 0) * ((q₁ L) 1 - o 1) - ((q₂ L) 1 - o 1) * ((q₁ L) 0 - o 0)) *
            (((q₃ L) 0 - o 0) * ((q₀ L) 1 - o 1) - ((q₃ L) 1 - o 1) * ((q₀ L) 0 - o 0)) ≠ 0 ∧
          (((q₂ L) 0 - o 0) * ((q₀ L) 1 - o 1) - ((q₂ L) 1 - o 1) * ((q₀ L) 0 - o 0)) *
            (((q₃ L) 0 - o 0) * ((q₁ L) 1 - o 1) - ((q₃ L) 1 - o 1) * ((q₁ L) 0 - o 0)) =
          χ L * ((((q₂ L) 0 - o 0) * ((q₁ L) 1 - o 1) - ((q₂ L) 1 - o 1) * ((q₁ L) 0 - o 0)) *
            (((q₃ L) 0 - o 0) * ((q₀ L) 1 - o 1) - ((q₃ L) 1 - o 1) * ((q₀ L) 0 - o 0))) := by
  intro S B hB
  classical
  have hkey := fun_injOn S
  have exists_data : ∀ L : AffineSubspace ℝ ℝ², ∃ (p : Fin 4 → ℝ²) (t₁ t₂ : ℝ),
      (L ∈ B →
        S.filter (fun q => q ∈ L) = {p 0, p 1, p 2, p 3} ∧
        p 0 ≠ p 3 ∧
        0 < t₁ ∧ t₁ < t₂ ∧ t₂ < 1 ∧
        p 1 = AffineMap.lineMap (p 0) (p 3) t₁ ∧
        p 2 = AffineMap.lineMap (p 0) (p 3) t₂) := by
    intro L
    by_cases hL : L ∈ B
    · let Fl : Finset ℝ² := S.filter (fun q => q ∈ L)
      have hFl : Fl.card = 4 := OMA.R_Erdos101_erdos_101_R39.four_points (hB L hL)
      let Gl : Finset ℝ := Fl.image (fun_ (goodC S))
      have hinj : Set.InjOn (fun_ (goodC S)) (Fl : Set ℝ²) :=
        Set.InjOn.mono (by intro x hx; exact (Finset.mem_filter.mp hx).1) hkey
      have hGl : Gl.card = 4 := by
        rw [Finset.card_image_of_injOn hinj, hFl]
      let e : Fin 4 → ℝ := fun i => Gl.orderEmbOfFin hGl i
      have he_mem : ∀ i : Fin 4, e i ∈ Gl := fun i => Finset.orderEmbOfFin_mem Gl hGl i
      have hex : ∀ i : Fin 4, ∃ q : ℝ², q ∈ Fl ∧ fun_ (goodC S) q = e i := fun i =>
        Finset.mem_image.mp (he_mem i)
      choose p hp using hex
      have hinjp : Function.Injective p := by
        intro i j hij
        have heij : e i = e j := by rw [← (hp i).2, ← (hp j).2, hij]
        exact (Gl.orderEmbOfFin hGl).injective heij
      have himgcard : (Finset.univ.image p).card = 4 := by
        rw [Finset.card_image_of_injective _ hinjp]
        simp
      have hsub : Finset.univ.image p ⊆ Fl := by
        intro x hx
        obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hx
        exact (hp i).1
      have himg : Fl = Finset.univ.image p := by
        symm
        exact Finset.eq_of_subset_of_card_le hsub (le_of_eq (by rw [hFl, himgcard]))
      have hlit : (Finset.univ.image p : Finset ℝ²) = {p 0, p 1, p 2, p 3} := by
        ext x
        simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_insert,
          Finset.mem_singleton]
        constructor
        · rintro ⟨i, rfl⟩
          fin_cases i <;> simp
        · rintro (rfl | rfl | rfl | rfl)
          exacts [⟨0, rfl⟩, ⟨1, rfl⟩, ⟨2, rfl⟩, ⟨3, rfl⟩]
      have h01 : e 0 < e 1 := (Gl.orderEmbOfFin hGl).lt_iff_lt.mpr (by decide)
      have h12 : e 1 < e 2 := (Gl.orderEmbOfFin hGl).lt_iff_lt.mpr (by decide)
      have h23 : e 2 < e 3 := (Gl.orderEmbOfFin hGl).lt_iff_lt.mpr (by decide)
      have hF01 : fun_ (goodC S) (p 0) < fun_ (goodC S) (p 1) := by
        rw [(hp 0).2, (hp 1).2]; exact h01
      have hF12 : fun_ (goodC S) (p 1) < fun_ (goodC S) (p 2) := by
        rw [(hp 1).2, (hp 2).2]; exact h12
      have hF23 : fun_ (goodC S) (p 2) < fun_ (goodC S) (p 3) := by
        rw [(hp 2).2, (hp 3).2]; exact h23
      have hp3ne : p 0 ≠ p 3 := by
        intro h
        have : e 0 = e 3 := by rw [← (hp 0).2, ← (hp 3).2, h]
        exact (ne_of_lt (lt_trans h01 (lt_trans h12 h23))) this
      have hm0L : p 0 ∈ L := (Finset.mem_filter.mp (hp 0).1).2
      have hm1L : p 1 ∈ L := (Finset.mem_filter.mp (hp 1).1).2
      have hm2L : p 2 ∈ L := (Finset.mem_filter.mp (hp 2).1).2
      have hm3L : p 3 ∈ L := (Finset.mem_filter.mp (hp 3).1).2
      have hline : L = line[ℝ, p 0, p 3] :=
        (OMA.R_Erdos101_erdos_101_R39.line_through (hB L hL) hm0L hm3L hp3ne).symm
      have h1line : p 1 ∈ line[ℝ, p 0, p 3] := by
        rwa [hline] at hm1L
      have h2line : p 2 ∈ line[ℝ, p 0, p 3] := by
        rwa [hline] at hm2L
      obtain ⟨t₁, ht₁⟩ :=
        (mem_affineSpan_pair_iff_exists_lineMap_eq (p₁ := p 0) (p₂ := p 3)).mp h1line
      obtain ⟨t₂, ht₂⟩ :=
        (mem_affineSpan_pair_iff_exists_lineMap_eq (p₁ := p 0) (p₂ := p 3)).mp h2line
      have hf1 : (1 - t₁) * fun_ (goodC S) (p 0) +
          t₁ * fun_ (goodC S) (p 3) = fun_ (goodC S) (p 1) := by
        rw [← ht₁, fun_lineMap]
      have hf2 : (1 - t₂) * fun_ (goodC S) (p 0) +
          t₂ * fun_ (goodC S) (p 3) = fun_ (goodC S) (p 2) := by
        rw [← ht₂, fun_lineMap]
      have hden : 0 < fun_ (goodC S) (p 3) - fun_ (goodC S) (p 0) := by linarith
      have ht₁eq : t₁ = (fun_ (goodC S) (p 1) - fun_ (goodC S) (p 0)) /
          (fun_ (goodC S) (p 3) - fun_ (goodC S) (p 0)) := by
        apply (eq_div_iff hden.ne').mpr
        nlinarith [hf1]
      have ht₂eq : t₂ = (fun_ (goodC S) (p 2) - fun_ (goodC S) (p 0)) /
          (fun_ (goodC S) (p 3) - fun_ (goodC S) (p 0)) := by
        apply (eq_div_iff hden.ne').mpr
        nlinarith [hf2]
      have hpos1 : 0 < t₁ := by
        rw [ht₁eq]
        exact div_pos (by linarith) hden
      have hpos2 : 0 < t₂ := by
        rw [ht₂eq]
        exact div_pos (by linarith) hden
      have hlt12 : t₁ < t₂ := by
        rw [ht₁eq, ht₂eq]
        exact div_lt_div_of_pos_right (by linarith) hden
      have hlt23 : t₂ < 1 := by
        rw [ht₂eq]
        exact (div_lt_one hden).mpr (by linarith)
      refine ⟨p, t₁, t₂, fun _ => ⟨?_, hp3ne, hpos1, hlt12, hlt23, ht₁.symm, ht₂.symm⟩⟩
      change Fl = {p 0, p 1, p 2, p 3}
      rw [himg, hlit]
    · exact ⟨fun _ => 0, 0, 0, fun h => absurd h hL⟩
  choose p t₁ t₂ hdata using exists_data
  refine ⟨fun L => p L 0, fun L => p L 1, fun L => p L 2, fun L => p L 3,
    fun L => t₂ L * (1 - t₁ L) / (t₂ L - t₁ L), ?_⟩
  intro L hL
  obtain ⟨heq, hp03, hpos1, hlt12, hlt23, hp1, hp2⟩ := hdata L hL
  have hm0 : p L 0 ∈ L := by
    have : p L 0 ∈ S.filter (fun q => q ∈ L) := by rw [heq]; simp
    exact (Finset.mem_filter.mp this).2
  have hm3 : p L 3 ∈ L := by
    have : p L 3 ∈ S.filter (fun q => q ∈ L) := by rw [heq]; simp
    exact (Finset.mem_filter.mp this).2
  have hline : line[ℝ, p L 0, p L 3] = L :=
    OMA.R_Erdos101_erdos_101_R39.line_through (hB L hL) hm0 hm3 hp03
  refine ⟨heq, ?_, ?_⟩
  · show 1 < t₂ L * (1 - t₁ L) / (t₂ L - t₁ L)
    have hd : 0 < t₂ L - t₁ L := by linarith
    rw [lt_div_iff₀ hd]
    have hp : 0 < 1 - t₂ L := by linarith
    nlinarith [mul_pos hpos1 hp]
  · intro o ho
    have ho' : o ∉ line[ℝ, p L 0, p L 3] := by rw [hline]; exact ho
    have hres := line_four_cross (o := o) (a := p L 0) (b := p L 3)
      (p1 := p L 1) (p2 := p L 2) (t1 := t₁ L) (t2 := t₂ L)
      hp03 ho' hp1 hp2 hpos1 hlt12 hlt23
    constructor
    · simpa [cr, PiLp.sub_apply] using hres.1
    · simpa [cr, PiLp.sub_apply] using hres.2

end

end OMA.Erdos101R39

open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R39.H1 := by
  unfold OMA.R_Erdos101_erdos_101_R39.H1
  refine ⟨?_, OMA.Erdos101R39.part2⟩
  intro o u v u' v' p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃ r₀ r₁ r₂ r₃ s₀ s₁ s₂ s₃
    huv hu'v' ho ho' hp₀ hp₁ hp₂ hp₃ hq₀ hq₁ hq₂ hq₃
    hq₀ne hq₁ne hq₂ne hq₃ne hl₀ hl₁ hl₂ hl₃
  exact OMA.Erdos101R39.chasles o u v u' v' p₀ p₁ p₂ p₃ q₀ q₁ q₂ q₃
    r₀ r₁ r₂ r₃ s₀ s₁ s₂ s₃ huv hu'v' ho ho' hp₀ hp₁ hp₂ hp₃ hq₀ hq₁ hq₂ hq₃
    hq₀ne hq₁ne hq₂ne hq₃ne hl₀ hl₁ hl₂ hl₃
