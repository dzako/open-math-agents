import OMAReductions.R_mo_250801_R2
import Mathlib

/-! Minkowski's convex body theorem for the ternary congruence lattice: the lattice
  has covolume at most abc, and the ellipsoid ax²+by²+cz² < 2abc has volume
  (8√2π/3)·abc > 8·abc, so it contains a nonzero lattice point. -/

open MeasureTheory Module Submodule ZLattice

namespace OMA.P_mo_250801_R2_H1

/-- integer embedding -/
noncomputable def emb : (Fin 3 → ℤ) →+ (Fin 3 → ℝ) := AddMonoidHom.compLeft (Int.castAddHom ℝ) (Fin 3)

lemma emb_apply (v : Fin 3 → ℤ) (i : Fin 3) : emb v i = (v i : ℝ) := rfl

lemma emb_injective : Function.Injective emb := by
  intro u v h; funext i; have := congrFun h i; simpa [emb_apply] using this

noncomputable abbrev L₂ : Submodule ℤ (Fin 3 → ℝ) := span ℤ (Set.range (Pi.basisFun ℝ (Fin 3)))

lemma L₂_eq : L₂.toAddSubgroup = (⊤ : AddSubgroup (Fin 3 → ℤ)).map emb := by
  ext v
  simp only [Submodule.mem_toAddSubgroup, AddSubgroup.mem_map, AddSubgroup.mem_top, true_and]
  rw [Module.Basis.mem_span_iff_repr_mem]
  simp only [Pi.basisFun_repr]
  constructor
  · intro h
    choose w hw using h
    exact ⟨w, funext fun i => by simpa [emb_apply] using hw i⟩
  · rintro ⟨w, rfl⟩ i
    exact ⟨w i, by simp [emb_apply]⟩

lemma covol_L₂ : covolume L₂ = 1 := by
  rw [covolume_eq_measure_fundamentalDomain L₂ volume
    (ZSpan.isAddFundamentalDomain (Pi.basisFun ℝ (Fin 3)) volume),
    ZSpan.volume_real_fundamentalDomain, ← Pi.basisFun_det_apply, Module.Basis.det_self]
  simp


/-- the congruence map -/
noncomputable def ψ (a b c : ℕ) (r s t : ℤ) : (Fin 3 → ℤ) →+ ZMod a × ZMod b × ZMod c where
  toFun v := (((v 1 - r * v 2 : ℤ) : ZMod a), ((v 2 - s * v 0 : ℤ) : ZMod b),
    ((v 0 - t * v 1 : ℤ) : ZMod c))
  map_zero' := by simp
  map_add' u v := by
    simp only [Pi.add_apply]
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;> simp <;> ring

lemma index_ker_le (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (r s t : ℤ) :
    (ψ a b c r s t).ker.index ≤ a * b * c := by
  rw [AddSubgroup.index_ker]
  calc Nat.card (ψ a b c r s t).range ≤ Nat.card (ZMod a × ZMod b × ZMod c) :=
        Nat.card_le_card_of_injective _ Subtype.val_injective
    _ = a * b * c := by simp [Nat.card_prod, Nat.card_zmod, mul_assoc]

noncomputable abbrev L₁ (a b c : ℕ) (r s t : ℤ) : Submodule ℤ (Fin 3 → ℝ) :=
  ((ψ a b c r s t).ker.map emb).toIntSubmodule

lemma L₁_le (a b c : ℕ) (r s t : ℤ) : L₁ a b c r s t ≤ L₂ := by
  intro x hx
  have : x ∈ L₂.toAddSubgroup := by
    rw [L₂_eq]
    obtain ⟨v, -, rfl⟩ := hx
    exact ⟨v, trivial, rfl⟩
  exact this

instance (a b c : ℕ) (r s t : ℤ) : DiscreteTopology (L₁ a b c r s t) :=
  DiscreteTopology.of_subset (s := (L₂ : Set (Fin 3 → ℝ))) (inferInstanceAs (DiscreteTopology L₂))
    (L₁_le a b c r s t)

lemma smul_mem_L₁ (a b c : ℕ) (r s t : ℤ) (i : Fin 3) :
    ((a * b * c : ℕ) : ℝ) • Pi.single i (1 : ℝ) ∈ L₁ a b c r s t := by
  refine ⟨fun j => if j = i then ((a * b * c : ℕ) : ℤ) else 0, ?_, ?_⟩
  · show ψ a b c r s t _ = 0
    simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
    have hA : ((a * b * c : ℕ) : ℤ) = (a : ℤ) * (b * c) := by push_cast; ring
    have hB : ((a * b * c : ℕ) : ℤ) = (b : ℤ) * (a * c) := by push_cast; ring
    have hC : ((a * b * c : ℕ) : ℤ) = (c : ℤ) * (a * b) := by push_cast; ring
    refine Prod.ext ?_ (Prod.ext ?_ ?_) <;>
      simp only [Prod.fst_zero, Prod.snd_zero] <;>
      rw [ZMod.intCast_zmod_eq_zero_iff_dvd] <;>
      fin_cases i <;> simp [hA, hB, hC, Dvd.intro, dvd_mul_right, dvd_sub, dvd_mul_of_dvd_right]
  · funext j
    simp only [emb_apply, Pi.smul_apply, smul_eq_mul]
    by_cases h : j = i
    · subst h; simp
    · simp [h, Pi.single_apply]

instance (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (r s t : ℤ) :
    IsZLattice ℝ (L₁ a b c r s t) where
  span_top := by
    rw [eq_top_iff, ← (Pi.basisFun ℝ (Fin 3)).span_eq, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hN : ((a * b * c : ℕ) : ℝ) ≠ 0 := by
      have : a * b * c ≠ 0 := by
        simp [NeZero.ne a, NeZero.ne b, NeZero.ne c]
      exact_mod_cast this
    have h := Submodule.smul_mem (span ℝ (L₁ a b c r s t : Set (Fin 3 → ℝ)))
      ((a * b * c : ℕ) : ℝ)⁻¹ (subset_span (smul_mem_L₁ a b c r s t i))
    rwa [smul_smul, inv_mul_cancel₀ hN, one_smul, ← Pi.basisFun_apply] at h

lemma covol_L₁_le (a b c : ℕ) [NeZero a] [NeZero b] [NeZero c] (r s t : ℤ) :
    covolume (L₁ a b c r s t) ≤ a * b * c := by
  have h := covolume_div_covolume_eq_relIndex (L₁ a b c r s t) L₂ (L₁_le a b c r s t)
  rw [covol_L₂, div_one] at h
  rw [h]
  have : (L₁ a b c r s t).toAddSubgroup.relIndex L₂.toAddSubgroup ≤ a * b * c := by
    rw [L₂_eq, AddSubgroup.toIntSubmodule_toAddSubgroup, AddSubgroup.relIndex_map_map_of_injective _ _ emb_injective, AddSubgroup.relIndex_top_right]
    exact index_ker_le a b c r s t
  exact_mod_cast this


/-- diagonal scaling -/
noncomputable def T (a b c : ℕ) : (Fin 3 → ℝ) →ₗ[ℝ] (Fin 3 → ℝ) :=
  Matrix.toLin' (Matrix.diagonal ![Real.sqrt a, Real.sqrt b, Real.sqrt c])

lemma det_T (a b c : ℕ) : LinearMap.det (T a b c) = Real.sqrt a * Real.sqrt b * Real.sqrt c := by
  simp [T, LinearMap.det_toLin', Matrix.det_diagonal, Fin.prod_univ_three]

/-- the ellipsoid -/
noncomputable def S (a b c : ℕ) : Set (Fin 3 → ℝ) :=
  T a b c ⁻¹' (WithLp.toLp 2 ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * a * b * c)))

lemma mem_S {a b c : ℕ} {v : Fin 3 → ℝ} (h : v ∈ S a b c) :
    a * v 0 ^ 2 + b * v 1 ^ 2 + c * v 2 ^ 2 < 2 * a * b * c := by
  simp only [S, Set.mem_preimage, mem_ball_zero_iff, EuclideanSpace.norm_eq] at h
  have hQ : 0 ≤ (a : ℝ) * v 0 ^ 2 + b * v 1 ^ 2 + c * v 2 ^ 2 := by positivity
  have e : ∑ i, ‖(WithLp.toLp 2 (T a b c v)) i‖ ^ 2 = a * v 0 ^ 2 + b * v 1 ^ 2 + c * v 2 ^ 2 := by
    simp [T, Fin.sum_univ_three, Matrix.mulVec_diagonal, mul_pow]
  rw [e] at h
  exact (Real.sqrt_lt_sqrt_iff hQ).mp h

lemma S_symm (a b c : ℕ) : ∀ x ∈ S a b c, -x ∈ S a b c := by
  intro x hx
  simp only [S, Set.mem_preimage, map_neg, mem_ball_zero_iff] at hx ⊢
  simpa [norm_neg] using hx

lemma S_convex (a b c : ℕ) : Convex ℝ (S a b c) := by
  have := (convex_ball (0 : EuclideanSpace ℝ (Fin 3)) (Real.sqrt (2 * a * b * c))).linear_preimage
    ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap ∘ₗ T a b c)
  have e : S a b c = ((WithLp.linearEquiv 2 ℝ (Fin 3 → ℝ)).symm.toLinearMap ∘ₗ T a b c) ⁻¹'
      Metric.ball 0 (Real.sqrt (2 * a * b * c)) := rfl
  rw [e]; exact this

lemma vol_S (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    volume (S a b c) = ENNReal.ofReal (|(Real.sqrt a * Real.sqrt b * Real.sqrt c)⁻¹| *
      (Real.sqrt (2 * a * b * c) ^ 3 * (Real.pi * 4 / 3))) := by
  have hd : LinearMap.det (T a b c) ≠ 0 := by
    rw [det_T]; positivity
  rw [S, Measure.addHaar_preimage_linearMap _ hd,
    (PiLp.volume_preserving_toLp (Fin 3)).measure_preimage measurableSet_ball.nullMeasurableSet,
    EuclideanSpace.volume_ball_fin_three, det_T, ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_mul (by positivity), ENNReal.ofReal_pow (by positivity)]

lemma key_ineq (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) :
    (a * b * c : ℝ) * 2 ^ 3 < |(Real.sqrt a * Real.sqrt b * Real.sqrt c)⁻¹| *
      (Real.sqrt (2 * a * b * c) ^ 3 * (Real.pi * 4 / 3)) := by
  set p := Real.sqrt a * Real.sqrt b * Real.sqrt c with hp
  have hp0 : 0 < p := by positivity
  have hp2 : p ^ 2 = a * b * c := by
    rw [hp, mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
  have hR : Real.sqrt (2 * a * b * c) = Real.sqrt 2 * p := by
    rw [hp, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity),
      ← Real.sqrt_mul (by positivity)]
    ring_nf
  have h2 : (1.4 : ℝ) < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h22 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  rw [abs_of_pos (inv_pos.mpr hp0), hR, ← hp2]
  have hpi := Real.pi_gt_three
  have : p⁻¹ * ((Real.sqrt 2 * p) ^ 3 * (Real.pi * 4 / 3)) =
      p ^ 2 * (Real.sqrt 2 * Real.sqrt 2 ^ 2 * (Real.pi * 4 / 3)) := by
    field_simp
  rw [this, h22]
  have hp2pos : 0 < p ^ 2 := by positivity
  apply mul_lt_mul_of_pos_left _ hp2pos
  nlinarith


theorem main (a b c : ℕ) (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (r s t : ℤ) :
    ∃ x y z : ℤ, (x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0) ∧
      (a : ℤ) ∣ y - r*z ∧ (b : ℤ) ∣ z - s*x ∧ (c : ℤ) ∣ x - t*y ∧
      (a : ℤ)*x^2 + b*y^2 + c*z^2 < 2*(a*b*c : ℤ) := by
  have : NeZero a := ⟨ha.ne'⟩
  have : NeZero b := ⟨hb.ne'⟩
  have : NeZero c := ⟨hc.ne'⟩
  let L := L₁ a b c r s t
  let b₀ := Module.Free.chooseBasis ℤ L
  have fund := ZLattice.isAddFundamentalDomain b₀ volume
  have hF : volume (ZSpan.fundamentalDomain (b₀.ofZLatticeBasis ℝ)) =
      ENNReal.ofReal (covolume L) := by
    rw [covolume_eq_measure_fundamentalDomain L volume fund,
      ofReal_measureReal (ZSpan.fundamentalDomain_isBounded _).measure_lt_top.ne]
  have : Countable L.toAddSubgroup := inferInstanceAs (Countable L)
  have hcov := covol_L₁_le a b c r s t
  have hpos := covolume_pos L volume
  obtain ⟨x, hx0, hxS⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_lt_measure
    (L := L.toAddSubgroup) fund (S_symm a b c) (S_convex a b c) (by
      rw [hF, vol_S a b c ha hb hc, Module.finrank_fin_fun,
        show (2 : ENNReal) ^ 3 = ENNReal.ofReal (2 ^ 3) by norm_num,
        ← ENNReal.ofReal_mul hpos.le, ENNReal.ofReal_lt_ofReal_iff (by
          have := key_ineq a b c ha hb hc; nlinarith)]
      have := key_ineq a b c ha hb hc
      nlinarith)
  obtain ⟨v, hv, hvx⟩ : ∃ v ∈ (ψ a b c r s t).ker, emb v = (x : Fin 3 → ℝ) := x.2
  have hψ : ψ a b c r s t v = 0 := hv
  simp only [ψ, AddMonoidHom.coe_mk, ZeroHom.coe_mk, Prod.mk_eq_zero,
    ZMod.intCast_zmod_eq_zero_iff_dvd] at hψ
  obtain ⟨h1, h2, h3⟩ := hψ
  refine ⟨v 0, v 1, v 2, ?_, h1, h2, h3, ?_⟩
  · by_contra! hz
    apply hx0
    apply Subtype.ext
    rw [← hvx]
    have : v = 0 := by
      funext i; fin_cases i
      · exact hz.1
      · exact hz.2.1
      · exact hz.2.2
    simp [this]
  · rw [← hvx] at hxS
    have := mem_S hxS
    simp only [emb_apply] at this
    have h' : (((a : ℤ) * v 0 ^ 2 + b * v 1 ^ 2 + c * v 2 ^ 2 : ℤ) : ℝ) <
        ((2 * (a * b * c : ℤ) : ℤ) : ℝ) := by push_cast; linarith
    exact_mod_cast h'

end OMA.P_mo_250801_R2_H1

theorem OMA.solution : OMA.R_mo_250801_R2.H1 := by
  intro a b c ha hb hc r s t
  exact OMA.P_mo_250801_R2_H1.main a b c ha hb hc r s t
