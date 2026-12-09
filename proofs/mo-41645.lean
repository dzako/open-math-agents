import OMAStatements.S_mo_41645
import Mathlib


namespace OMA.S_mo_41645

variable {R : Type*} [Ring R]
theorem df [IsDomain R] {a b : R} (h : a * b = 1) : b * a = 1 := by
  have ha : a ≠ 0 := by rintro rfl; simp at h
  have : a * (b * a - 1) = 0 := by rw [mul_sub, ← mul_assoc, h, one_mul, mul_one, sub_self]
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_left ha)

theorem isUnit_S [IsDomain R] {S : Subring R} {v s : S} (h : v * s = 1) : IsUnit s := by
  have h' : (v : R) * (s : R) = 1 := by rw [← Subring.coe_mul, h]; rfl
  have h2 : s * v = 1 := Subtype.ext (by simpa using df h')
  exact ⟨⟨s, v, h2, h⟩, rfl⟩

theorem lp_ne_zero [IsDomain R] {S : Subring R} {y : R} (h : LeftPrimitive S y) : y ≠ 0 := by
  rintro rfl
  have := h 0 0 (by simp)
  simp at this

theorem part1_fwd [IsDomain R] (S : Subring R)
    (H : ∀ x : R, x ≠ 0 → FactorsUniquely S x) :
    (∀ s : S, IsUnit (s : R) → IsUnit s) ∧ CoversIntersections S := by
  constructor
  · intro s hs
    obtain ⟨⟨t0, y0, -, hy0⟩, -⟩ := H 1 one_ne_zero
    have hy0ne := lp_ne_zero hy0
    obtain ⟨us, hus⟩ := hs
    have hsr : (s : R) * (↑us⁻¹ : R) = 1 := by rw [← hus]; simp
    have hprim : LeftPrimitive S ((↑us⁻¹ : R) * y0) := by
      intro s2 w hw
      have : ((s * s2 : S) : R) * w = y0 := by
        rw [Subring.coe_mul, mul_assoc, hw, ← mul_assoc, hsr, one_mul]
      obtain ⟨v, hv⟩ := hy0 _ _ this
      obtain ⟨vi, hvi⟩ : ∃ vi : S, vi * (s * s2) = 1 := ⟨↑v⁻¹, by rw [← hv]; simp⟩
      exact isUnit_S (v := vi * s) (by rw [mul_assoc]; exact hvi)
    obtain ⟨u, hu1, -⟩ := (H y0 hy0ne).2 1 s y0 ((↑us⁻¹ : R) * y0) (by simp)
      (by rw [← mul_assoc, hsr, one_mul]) hy0 hprim
    rw [hu1, one_mul]; exact u.isUnit
  · intro s t x hx ⟨a, ha⟩ ⟨b, hb⟩
    obtain ⟨⟨w, y, hwy, hy⟩, huniq⟩ := H x hx
    have hfac : ∀ (s : S) (a : R), x = s * a → s ∣ w := by
      intro s a ha
      have ha0 : a ≠ 0 := by rintro rfl; simp at ha; exact hx ha
      obtain ⟨⟨s1, y1, hs1, hy1⟩, -⟩ := H a ha0
      obtain ⟨u, hu, -⟩ := huniq w (s * s1) y y1 hwy (by rw [Subring.coe_mul, mul_assoc, hs1, ha])
        hy hy1
      refine ⟨s1 * ↑u⁻¹, ?_⟩
      rw [← mul_assoc, hu]; simp [mul_assoc]
    exact ⟨w, hfac s a ha, hfac t b hb, ⟨y, hwy.symm⟩⟩

theorem part1_bwd [IsDomain R] [IsNoetherianRing R] (S : Subring R)
    (hu : ∀ s : S, IsUnit (s : R) → IsUnit s) (hc : CoversIntersections S) :
    ∀ x : R, x ≠ 0 → FactorsUniquely S x := by
  intro x hx
  constructor
  · let A : Set (Submodule R R) :=
      {I | ∃ (s : S) (y : R), (s : R) * y = x ∧ I = Submodule.span R {y}}
    have hA : A.Nonempty := ⟨_, 1, x, by simp, rfl⟩
    obtain ⟨I, ⟨s0, y0, hs0, rfl⟩, hmax⟩ :=
      set_has_maximal_iff_noetherian.mpr (inferInstance : IsNoetherian R R) A hA
    refine ⟨s0, y0, hs0, ?_⟩
    intro s' w hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw; subst hw; simp at hs0; exact hx hs0.symm
    have hle : Submodule.span R {y0} ≤ Submodule.span R {w} := by
      rw [Submodule.span_singleton_le_iff_mem, Submodule.mem_span_singleton]
      exact ⟨s', by rw [← hw]; rfl⟩
    have hmem : Submodule.span R {w} ∈ A :=
      ⟨s0 * s', w, by rw [Subring.coe_mul, mul_assoc, hw, hs0], rfl⟩
    have heq : Submodule.span R {y0} = Submodule.span R {w} := by
      by_contra hne
      exact hmax _ hmem (lt_of_le_of_ne hle hne)
    have : w ∈ Submodule.span R {y0} := by rw [heq]; exact Submodule.mem_span_singleton_self w
    obtain ⟨r, hr⟩ := Submodule.mem_span_singleton.mp this
    rw [smul_eq_mul, ← hw, ← mul_assoc] at hr
    have h1 : r * s' = 1 := by
      have : (r * s' - 1) * w = 0 := by rw [sub_mul, hr, one_mul, sub_self]
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hw0)
    exact hu s' ⟨⟨s', r, df h1, h1⟩, rfl⟩
  · intro s t y z hsy htz hy hz
    have hs0 : (s : R) ≠ 0 := by rintro h; rw [h, zero_mul] at hsy; exact hx hsy.symm
    obtain ⟨u, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc'⟩⟩ := hc s t x hx ⟨y, hsy.symm⟩ ⟨z, htz.symm⟩
    have hy' : y = a * c := by
      apply mul_left_cancel₀ hs0
      rw [hsy, hc', ha, Subring.coe_mul, mul_assoc]
    have hz' : z = b * c := by
      have ht0 : (t : R) ≠ 0 := by rintro h; rw [h, zero_mul] at htz; exact hx htz.symm
      apply mul_left_cancel₀ ht0
      rw [htz, hc', hb, Subring.coe_mul, mul_assoc]
    obtain ⟨ua, rfl⟩ := hy (a) c hy'.symm
    obtain ⟨ub, rfl⟩ := hz (b) c hz'.symm
    refine ⟨ua * ub⁻¹, ?_, ?_⟩
    · have : t = s * ua * ub⁻¹ := by rw [← ha, hb]; simp [mul_assoc]
      rw [this]; simp [mul_assoc]
    · rw [hy', hz']
      have : (ub : S) * ↑ub⁻¹ = 1 := by simp
      simp only [Units.val_mul, Subring.coe_mul, mul_assoc]
      congr 1
      rw [← mul_assoc, ← Subring.coe_mul, Units.inv_mul, Subring.coe_one, one_mul]


end OMA.S_mo_41645

open OMA.S_mo_41645

theorem OMA.solution : type_of% @OMA.S_mo_41645.main := by
  intro R _ _ _ S _
  refine ⟨⟨part1_fwd S, fun h => part1_bwd S h.1 h.2⟩, ?_, ?_⟩
  · intro H
    obtain ⟨⟨s0, y0, hs0, hy0⟩, huniq⟩ := H 0
    have hy0ne := lp_ne_zero hy0
    have key : ∀ z, LeftPrimitive S z → ∃ v : S, z = v * y0 := by
      intro z hz
      obtain ⟨u, -, hu⟩ := huniq 0 0 y0 z (by simp) (by simp) hy0 hz
      refine ⟨↑u⁻¹, ?_⟩
      rw [hu, ← mul_assoc, ← Subring.coe_mul, Units.inv_mul, Subring.coe_one, one_mul]
    have rep : ∀ r : R, ∃ v : S, r = v * y0 := by
      intro r
      by_cases hr : r = 0
      · exact ⟨0, by simp [hr]⟩
      obtain ⟨⟨s, y, hsy, hy⟩, -⟩ := H r
      obtain ⟨v, hv⟩ := key y hy
      exact ⟨s * v, by rw [← hsy, hv, Subring.coe_mul, mul_assoc]⟩
    obtain ⟨v1, hv1⟩ := rep (y0 * y0)
    have hy0S : y0 ∈ S := by
      have : y0 = v1 := mul_right_cancel₀ hy0ne hv1
      rw [this]; exact v1.2
    rw [Subring.eq_top_iff']
    intro r
    obtain ⟨v, hv⟩ := rep r
    rw [hv]; exact S.mul_mem v.2 hy0S
  · rintro rfl
    have lpu : ∀ y : R, LeftPrimitive (⊤ : Subring R) y → IsUnit y := by
      intro y hy
      obtain ⟨u, hu⟩ := hy ⟨y, trivial⟩ 1 (mul_one y)
      have := u.isUnit.map (Subring.topEquiv (R := R))
      rw [hu] at this
      simpa using this
    have lp1 : LeftPrimitive (⊤ : Subring R) 1 := by
      intro s y h
      exact ⟨⟨s, ⟨y, trivial⟩, Subtype.ext h, Subtype.ext (df h)⟩, rfl⟩
    intro x
    refine ⟨⟨⟨x, trivial⟩, 1, mul_one x, lp1⟩, ?_⟩
    intro s t y z hsy htz hy hz
    obtain ⟨uy, rfl⟩ := lpu y hy
    obtain ⟨uz, rfl⟩ := lpu z hz
    let w : (⊤ : Subring R)ˣ := ⟨⟨↑(uy * uz⁻¹), trivial⟩, ⟨↑(uz * uy⁻¹), trivial⟩,
      Subtype.ext (by simp [mul_assoc]), Subtype.ext (by simp [mul_assoc])⟩
    have hw : (((w : (⊤ : Subring R)) : R)) = ↑uy * ↑uz⁻¹ := by simp [w]
    refine ⟨w, ?_, ?_⟩
    · apply Subtype.ext
      rw [Subring.coe_mul, hw, ← mul_assoc, hsy, ← htz, mul_assoc]
      simp
    · rw [hw]; simp [mul_assoc]
