import OMAStatements.S_mo_153578

/-!
Proof of `OMA.S_mo_153578.main`: a topological group `G` is topologically isomorphic to the unitary
group of a unital complex `C*`-algebra `A` if and only if `MonoidAlgebra ℂ G` admits a `C*`-seminorm
`p` separating points of `G`, making `G` complete in the induced symbol metric, generating the
topology of `G`, and satisfying the unitary rounding property.

* `(→)`: Given `φ : G ≃ₜ* unitary A`, pull back the operator norm along the `*-algebra` morphism
  `MonoidAlgebra.lift ℂ A G (Subtype.val ∘ φ)` and verify rounding via continuous functional calculus
  `(star x * x)^{-1/2}` on `A`.
* `(←)`: Equip `MonoidAlgebra ℂ G` (via a wrapper `QAlg d`) with the seminorm `p`, take its
  `UniformSpace.Completion` (`CAlg d`), lift the `ℂ`-algebra and `C*`-ring structure by density,
  and check that `g ↦ [symbol g]` is a topological isomorphism onto `unitary (CAlg d)` via
  `roundsToSymbols` and `completeSymbols`.
-/

namespace OMA.P_mo_153578

open OMA.S_mo_153578
open scoped Topology

section AdjointProps

variable {G : Type*} [Group G]

private lemma ma_induction {P : MonoidAlgebra ℂ G → Prop} (h0 : P 0)
    (hstep : ∀ (g : G) (c : ℂ) (f : MonoidAlgebra ℂ G), P f → P (MonoidAlgebra.single g c + f))
    (a : MonoidAlgebra ℂ G) : P a := by
  rcases a with ⟨c⟩
  induction c using Finsupp.induction with
  | zero => exact h0
  | single_add g z f _ _ ih => exact hstep g z ⟨f⟩ ih

private lemma adjoint_single (g : G) (z : ℂ) :
    adjoint (MonoidAlgebra.single g z) = MonoidAlgebra.single g⁻¹ (star z) := by
  unfold adjoint
  change (Finsupp.single g z).sum (fun k c => MonoidAlgebra.single k⁻¹ (star c)) =
    MonoidAlgebra.single g⁻¹ (star z)
  rw [Finsupp.sum_single_index]
  simp

private lemma adjoint_zero : adjoint (0 : MonoidAlgebra ℂ G) = 0 := by
  unfold adjoint
  change (0 : G →₀ ℂ).sum (fun k c => MonoidAlgebra.single k⁻¹ (star c)) = 0
  simp

private lemma adjoint_add (a b : MonoidAlgebra ℂ G) :
    adjoint (a + b) = adjoint a + adjoint b := by
  unfold adjoint
  change (a.coeff + b.coeff).sum (fun k c => MonoidAlgebra.single k⁻¹ (star c)) =
    a.coeff.sum (fun k c => MonoidAlgebra.single k⁻¹ (star c)) +
    b.coeff.sum (fun k c => MonoidAlgebra.single k⁻¹ (star c))
  exact Finsupp.sum_add_index' (fun _ => by simp) (fun _ _ _ => by simp [MonoidAlgebra.single_add])

private lemma adjoint_smul (z : ℂ) (a : MonoidAlgebra ℂ G) :
    adjoint (z • a) = (star z) • adjoint a := by
  induction a using ma_induction with
  | h0 => simp [adjoint_zero]
  | hstep g c f ih =>
    rw [smul_add, adjoint_add, adjoint_add, smul_add, ih]
    congr 1
    rw [MonoidAlgebra.smul_single, adjoint_single, adjoint_single, MonoidAlgebra.smul_single,
      star_smul]

private lemma adjoint_neg (a : MonoidAlgebra ℂ G) : adjoint (-a) = -adjoint a := by
  rw [← neg_one_smul ℂ a, adjoint_smul, star_neg, star_one, neg_one_smul]

private lemma adjoint_sub (a b : MonoidAlgebra ℂ G) : adjoint (a - b) = adjoint a - adjoint b := by
  rw [sub_eq_add_neg, adjoint_add, adjoint_neg, ← sub_eq_add_neg]

private lemma adjoint_invol (a : MonoidAlgebra ℂ G) : adjoint (adjoint a) = a := by
  induction a using ma_induction with
  | h0 => simp [adjoint_zero]
  | hstep g c f ih =>
    rw [adjoint_add, adjoint_add, ih, adjoint_single, adjoint_single, inv_inv, star_star]

private lemma adjoint_one : adjoint (1 : MonoidAlgebra ℂ G) = 1 := by
  change adjoint (MonoidAlgebra.single (1 : G) (1 : ℂ)) = MonoidAlgebra.single 1 1
  rw [adjoint_single, inv_one, star_one]

private lemma adjoint_single_mul (g : G) (c : ℂ) (b : MonoidAlgebra ℂ G) :
    adjoint (MonoidAlgebra.single g c * b) = adjoint b * adjoint (MonoidAlgebra.single g c) := by
  induction b using ma_induction with
  | h0 => simp [adjoint_zero]
  | hstep h d e ihb =>
    rw [mul_add, adjoint_add, adjoint_add, add_mul, ihb]
    congr 1
    rw [MonoidAlgebra.single_mul_single, adjoint_single, adjoint_single, adjoint_single,
      MonoidAlgebra.single_mul_single, mul_inv_rev, star_mul]

private lemma adjoint_mul (a b : MonoidAlgebra ℂ G) :
    adjoint (a * b) = adjoint b * adjoint a := by
  induction a using ma_induction with
  | h0 => simp [adjoint_zero]
  | hstep g c f iha =>
    rw [add_mul, adjoint_add, adjoint_add, mul_add, iha, adjoint_single_mul]

private lemma symbol_mul (g h : G) :
    symbol (g * h) = symbol g * symbol h := by
  simp [symbol, MonoidAlgebra.single_mul_single]

private lemma symbol_one : symbol (1 : G) = 1 := rfl

private lemma adjoint_symbol (g : G) : adjoint (symbol g) = symbol g⁻¹ := by
  simp [symbol, adjoint_single]

end AdjointProps

section Forward

private lemma norm_one_le_one_of_cstar {A : Type*} [CStarAlgebra A] : ‖(1 : A)‖ ≤ 1 := by
  have h := CStarRing.norm_star_mul_self (x := (1 : A))
  simp only [star_one, mul_one] at h
  nlinarith [norm_nonneg (1 : A)]

private lemma spectrum_sub_one_lt {A : Type*} [CStarAlgebra A] {a : A} {η : ℝ} (hη : 0 < η)
    (ha : ‖a - 1‖ < η) {t : ℝ} (ht : t ∈ spectrum ℝ a) : |t - 1| < η := by
  by_contra hge
  have hle : η ≤ |t - 1| := le_of_not_gt hge
  have hne : t - 1 ≠ 0 := fun h0 => by rw [h0, abs_zero] at hle; linarith
  have hnorm : ‖(t - 1)⁻¹ • (a - 1)‖ < 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_inv]
    rw [inv_mul_lt_one₀ (by positivity)]
    exact lt_of_lt_of_le ha hle
  have hu : IsUnit (1 - (t - 1)⁻¹ • (a - 1)) := isUnit_one_sub_of_norm_lt_one hnorm
  have hunit_c : IsUnit (algebraMap ℝ A (t - 1)) := (Ne.isUnit hne).map (algebraMap ℝ A)
  have hmul : algebraMap ℝ A (t - 1) * (1 - (t - 1)⁻¹ • (a - 1)) = algebraMap ℝ A t - a := by
    rw [mul_sub, mul_one, ← Algebra.smul_def, smul_smul, mul_inv_cancel₀ hne, one_smul,
      map_sub, map_one]
    abel
  have htot : IsUnit (algebraMap ℝ A t - a) := by
    rw [← hmul]
    exact hunit_c.mul hu
  exact (spectrum.mem_iff.mp ht) htot

private lemma round_in_cstar {A : Type*} [CStarAlgebra A] {ε : ℝ} (hε : 0 < ε) :
    ∃ η : ℝ, 0 < η ∧ ∀ x : A, ‖star x * x - 1‖ < η → ‖x * star x - 1‖ < η →
      ∃ u : unitary A, ‖x - (u : A)‖ < ε := by
  refine ⟨min (1 / 4) (ε / 5), lt_min (by norm_num) (by linarith), fun x hl hr => ?_⟩
  set η := min (1 / 4 : ℝ) (ε / 5)
  have hη_pos : 0 < η := lt_min (by norm_num) (by linarith)
  have hη_le1 : η ≤ 1 / 4 := min_le_left _ _
  have hη_le2 : η ≤ ε / 5 := min_le_right _ _
  set a : A := star x * x
  have hsa : IsSelfAdjoint a := by simp [a]
  have hspec : ∀ t ∈ spectrum ℝ a, |t - 1| < η := fun t ht => spectrum_sub_one_lt hη_pos hl ht
  have hspec_pos : ∀ t ∈ spectrum ℝ a, 3 / 4 ≤ t ∧ t ≤ 5 / 4 := fun t ht => by
    have := abs_lt.mp (hspec t ht)
    constructor <;> linarith
  let f : ℝ → ℝ := fun t => (Real.sqrt t)⁻¹
  let r : A := cfc f a
  have hf_cont : ContinuousOn f (spectrum ℝ a) := by
    intro t ht
    have hsq : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr (by linarith [(hspec_pos t ht).1])
    exact (Real.continuous_sqrt.continuousAt.inv₀ hsq).continuousWithinAt
  have hid_cont : ContinuousOn (id : ℝ → ℝ) (spectrum ℝ a) := continuous_id.continuousOn
  have hr_star : star r = r := by
    dsimp only [r]
    rw [← cfc_star f a]
    simp [f]
  have hrar : r * a * r = 1 := by
    have h1 : r * a = cfc (fun t => f t * id t) a := by
      dsimp only [r]
      have hid : cfc id a = a := cfc_id ℝ a hsa
      conv_lhs => rhs; rw [← hid]
      exact (cfc_mul f id a hf_cont hid_cont).symm
    have h2 : r * a * r = cfc (fun t => (f t * id t) * f t) a := by
      rw [h1]
      dsimp only [r]
      exact (cfc_mul (fun t => f t * id t) f a (hf_cont.mul hid_cont) hf_cont).symm
    rw [h2]
    have hcongr : Set.EqOn (fun t => (f t * id t) * f t) (1 : ℝ → ℝ) (spectrum ℝ a) := by
      intro t ht
      have htpos : 0 < t := by linarith [(hspec_pos t ht).1]
      simp only [f, id, Pi.one_apply]
      have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt htpos.le
      have hsq_ne : Real.sqrt t ≠ 0 := Real.sqrt_ne_zero'.mpr htpos
      field_simp [hsq_ne]
      exact hsq.symm
    rw [cfc_congr hcongr, cfc_one ℝ a hsa]
  have hax : IsUnit a := by
    have hnorm : ‖1 - a‖ < 1 := by rw [norm_sub_rev]; linarith
    have hsub : 1 - (1 - a) = a := sub_sub_cancel 1 a
    rw [← hsub]
    exact isUnit_one_sub_of_norm_lt_one hnorm
  have hxa : IsUnit (x * star x) := by
    have hnorm : ‖1 - x * star x‖ < 1 := by rw [norm_sub_rev]; linarith
    have hsub : 1 - (1 - x * star x) = x * star x := sub_sub_cancel 1 (x * star x)
    rw [← hsub]
    exact isUnit_one_sub_of_norm_lt_one hnorm
  have hx_unit : IsUnit x := by
    obtain ⟨u1, hu1⟩ := hax
    obtain ⟨u2, hu2⟩ := hxa
    have hright_inv : x * ((u1⁻¹ : Aˣ).val * star x) = 1 := by
      have h1 : x * ((u1⁻¹ : Aˣ).val * star x) * (x * star x) = x * star x := by
        calc x * ((u1⁻¹ : Aˣ).val * star x) * (x * star x)
            = x * ((u1⁻¹ : Aˣ).val * (star x * x) * star x) := by simp only [mul_assoc]
          _ = x * ((u1⁻¹ : Aˣ).val * u1.val * star x) := by simp [a, hu1]
          _ = x * star x := by simp [u1.inv_mul]
      have h2 := congrArg (· * (u2⁻¹ : Aˣ).val) h1
      rw [mul_assoc (x * ((u1⁻¹ : Aˣ).val * star x)) (x * star x) (u2⁻¹ : Aˣ).val,
        ← hu2, u2.mul_inv, mul_one] at h2
      exact h2
    have hleft_inv : ((u1⁻¹ : Aˣ).val * star x) * x = 1 := by
      calc (u1⁻¹ : Aˣ).val * star x * x = (u1⁻¹ : Aˣ).val * a := by simp [a, mul_assoc]
        _ = (u1⁻¹ : Aˣ).val * u1.val := by rw [hu1]
        _ = 1 := u1.inv_mul
    exact ⟨⟨x, (u1⁻¹ : Aˣ).val * star x, hright_inv, hleft_inv⟩, rfl⟩
  have hr_unit : IsUnit r := by
    have hcomm : r * (a * r) = 1 := by rw [← mul_assoc]; exact hrar
    have hcomm2 : (a * r) * r = 1 := by
      have hc : Commute r a := by
        dsimp only [r]
        rw [Commute, SemiconjBy]
        have hid : cfc id a = a := cfc_id ℝ a hsa
        conv_lhs => rhs; rw [← hid]
        conv_rhs => lhs; rw [← hid]
        rw [← cfc_mul f id a hf_cont hid_cont, ← cfc_mul id f a hid_cont hf_cont]
        exact cfc_congr (fun t _ => mul_comm (f t) (id t))
      calc a * r * r = r * a * r := by rw [hc.eq]
        _ = 1 := hrar
    exact ⟨⟨r, a * r, hcomm, hcomm2⟩, rfl⟩
  let uval : A := x * r
  have hu_left : star uval * uval = 1 := by
    calc star (x * r) * (x * r) = star r * (star x * x) * r := by simp [star_mul, mul_assoc]
      _ = r * a * r := by rw [hr_star]
      _ = 1 := hrar
  have hu_unit : IsUnit uval := hx_unit.mul hr_unit
  have hu_right : uval * star uval = 1 := by
    obtain ⟨w, hw⟩ := hu_unit
    calc uval * star uval = uval * (star uval * (uval * (w⁻¹ : Aˣ).val)) := by
          rw [← hw, w.mul_inv, mul_one]
      _ = uval * ((star uval * uval) * (w⁻¹ : Aˣ).val) := by simp only [mul_assoc]
      _ = uval * (w⁻¹ : Aˣ).val := by rw [hu_left, one_mul]
      _ = 1 := by rw [← hw, w.mul_inv]
  refine ⟨⟨uval, hu_left, hu_right⟩, ?_⟩
  have hr_sub : 1 - r = cfc (fun t => 1 - f t) a := by
    dsimp only [r]
    rw [← cfc_one ℝ a hsa, ← cfc_sub (1 : ℝ → ℝ) f a continuous_one.continuousOn hf_cont]
    rfl
  have h1r_norm : ‖1 - r‖ ≤ 2 * η := by
    rw [hr_sub]
    apply norm_cfc_le (by linarith)
    intro t ht
    have ht1 : 3 / 4 ≤ t := (hspec_pos t ht).1
    have ht_pos : 0 < t := by linarith
    have hsq_ge : 1 / 2 ≤ Real.sqrt t := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      exact Real.sqrt_le_sqrt (by norm_num; linarith)
    have hsq_ne : Real.sqrt t ≠ 0 := by linarith
    have heq : 1 - f t = (t - 1) / (Real.sqrt t * (Real.sqrt t + 1)) := by
      simp only [f]
      have hsq2 : Real.sqrt t * Real.sqrt t = t := Real.mul_self_sqrt ht_pos.le
      field_simp [hsq_ne]
      linarith
    rw [Real.norm_eq_abs, heq, abs_div]
    have hden : 1 / 2 ≤ |Real.sqrt t * (Real.sqrt t + 1)| := by
      rw [abs_of_pos (by positivity)]
      nlinarith
    have hnum : |t - 1| ≤ η := (hspec t ht).le
    rw [div_le_iff₀ (by linarith)]
    nlinarith
  have hx_norm : ‖x‖ ≤ 2 := by
    have h2 : ‖x‖ * ‖x‖ = ‖a‖ := (CStarRing.norm_star_mul_self (x := x)).symm
    have ha_le : ‖a‖ ≤ 1 + η := by
      calc ‖a‖ = ‖(a - 1) + 1‖ := by rw [sub_add_cancel]
        _ ≤ ‖a - 1‖ + ‖(1 : A)‖ := norm_add_le _ _
        _ ≤ η + 1 := add_le_add hl.le norm_one_le_one_of_cstar
        _ = 1 + η := add_comm _ _
    nlinarith [norm_nonneg x]
  calc ‖x - (⟨uval, hu_left, hu_right⟩ : unitary A).val‖
      = ‖x * (1 - r)‖ := by simp [uval, mul_sub]
    _ ≤ ‖x‖ * ‖1 - r‖ := norm_mul_le _ _
    _ ≤ 2 * (2 * η) := mul_le_mul hx_norm h1r_norm (norm_nonneg _) (by norm_num)
    _ < ε := by linarith

private theorem forward_dir {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (A : Type*) [CStarAlgebra A] (φ : G ≃ₜ* unitary A) :
    admitsUnitarySeminorm (G := G) := by
  let Φ : MonoidAlgebra ℂ G →ₐ[ℂ] A :=
    MonoidAlgebra.lift ℂ A G { toFun := fun g => (φ g : A), map_one' := by simp, map_mul' := by simp }
  have hΦ_single : ∀ g z, Φ (MonoidAlgebra.single g z) = z • (φ g : A) := fun g z =>
    MonoidAlgebra.lift_single _ g z
  have hΦ_adj : ∀ a : MonoidAlgebra ℂ G, Φ (adjoint a) = star (Φ a) := by
    intro a
    induction a using ma_induction with
    | h0 => simp [adjoint_zero]
    | hstep g c f ih =>
      rw [adjoint_add, map_add, map_add, star_add, ih, adjoint_single, hΦ_single, hΦ_single,
        star_smul]
      congr 2
      change (φ g⁻¹ : unitary A).val = star (φ g : unitary A).val
      have hu_inv : ((φ g)⁻¹ : unitary A).val = star (φ g : unitary A).val := by
        calc ((φ g)⁻¹ : unitary A).val
            = ((φ g)⁻¹ : unitary A).val * ((φ g : unitary A).val * star (φ g : unitary A).val) := by
              rw [(φ g).2.2, mul_one]
          _ = (((φ g)⁻¹ * φ g : unitary A) : A) * star (φ g : unitary A).val := by
              rw [← mul_assoc]; rfl
          _ = star (φ g : unitary A).val := by
              rw [inv_mul_cancel]; change (1 : A) * _ = _; rw [one_mul]
      rw [map_inv, hu_inv]
  let p : RingSeminorm (MonoidAlgebra ℂ G) :=
    { toFun := fun a => ‖Φ a‖
      map_zero' := by simp
      add_le' := fun a b => by simp [map_add, norm_add_le]
      neg' := fun a => by simp [map_neg]
      mul_le' := fun a b => by simp [map_mul, norm_mul_le] }
  refine ⟨p, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro z a; change ‖Φ (z • a)‖ = ‖z‖ * ‖Φ a‖; rw [map_smul, norm_smul]
  · intro a; change ‖Φ (adjoint a)‖ = ‖Φ a‖; rw [hΦ_adj, norm_star]
  · intro a; change ‖Φ (adjoint a * a)‖ = ‖Φ a‖ ^ 2; rw [map_mul, hΦ_adj, CStarRing.norm_star_mul_self, sq]
  · intro g h hdist
    have h0 : ‖(φ g : A) - (φ h : A)‖ = 0 := by
      change ‖Φ (symbol g - symbol h)‖ = 0 at hdist
      simpa [symbol, map_sub, hΦ_single] using hdist
    have heq : (φ g : A) = (φ h : A) := sub_eq_zero.mp (norm_eq_zero.mp h0)
    exact φ.injective (Subtype.ext heq)
  · intro s hs
    have hcauchy : CauchySeq (fun n => (φ (s n) : A)) := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := hs ε hε
      refine ⟨N, fun m hm n hn => ?_⟩
      have h0 := hN m hm n hn
      change ‖Φ (symbol (s m) - symbol (s n))‖ < ε at h0
      simpa [dist_eq_norm, symbol, map_sub, hΦ_single] using h0
    obtain ⟨u, hu⟩ := cauchySeq_tendsto_of_complete hcauchy
    have hu_left : star u * u = 1 := by
      have hlim : Filter.Tendsto (fun n => star (φ (s n) : A) * (φ (s n) : A)) Filter.atTop
          (𝓝 (star u * u)) := (hu.star).mul hu
      have hconst : (fun n => star (φ (s n) : A) * (φ (s n) : A)) = fun _ => 1 := by
        funext n; exact Unitary.coe_star_mul_self (φ (s n))
      rw [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    have hu_right : u * star u = 1 := by
      have hlim : Filter.Tendsto (fun n => (φ (s n) : A) * star (φ (s n) : A)) Filter.atTop
          (𝓝 (u * star u)) := hu.mul (hu.star)
      have hconst : (fun n => (φ (s n) : A) * star (φ (s n) : A)) = fun _ => 1 := by
        funext n; exact Unitary.coe_mul_star_self (φ (s n))
      rw [hconst] at hlim
      exact tendsto_nhds_unique hlim tendsto_const_nhds
    let g : G := φ.symm ⟨u, hu_left, hu_right⟩
    refine ⟨g, fun ε hε => ?_⟩
    rw [Metric.tendsto_atTop] at hu
    obtain ⟨N, hN⟩ := hu ε hε
    refine ⟨N, fun n hn => ?_⟩
    have hgu : (φ g : A) = u := by simp [g]
    change ‖Φ (symbol (s n) - symbol g)‖ < ε
    simpa [symbol, map_sub, hΦ_single, hgu, dist_eq_norm] using hN n hn
  · intro ε hε
    obtain ⟨η, hη, hround⟩ := round_in_cstar (A := A) hε
    refine ⟨η, hη, fun a hl hr => ?_⟩
    have hl' : ‖star (Φ a) * Φ a - 1‖ < η := by
      change ‖Φ (adjoint a * a - 1)‖ < η at hl
      simpa [map_sub, map_mul, map_one, hΦ_adj] using hl
    have hr' : ‖Φ a * star (Φ a) - 1‖ < η := by
      change ‖Φ (a * adjoint a - 1)‖ < η at hr
      simpa [map_sub, map_mul, map_one, hΦ_adj] using hr
    obtain ⟨u, hu⟩ := hround (Φ a) hl' hr'
    refine ⟨φ.symm u, ?_⟩
    change ‖Φ (a - symbol (φ.symm u))‖ < ε
    simpa [symbol, map_sub, hΦ_single] using hu
  · intro S
    have hhomeo : IsOpen S ↔ IsOpen (φ.toHomeomorph '' S) :=
      φ.toHomeomorph.isOpen_image.symm
    rw [hhomeo, Metric.isOpen_iff]
    constructor
    · intro h g hg
      obtain ⟨ε, hε, hball⟩ := h (φ g) ⟨g, hg, rfl⟩
      refine ⟨ε, hε, fun k hk => ?_⟩
      have hdist : dist (φ k) (φ g) < ε := by
        change ‖Φ (symbol g - symbol k)‖ < ε at hk
        simpa [Subtype.dist_eq, dist_eq_norm, symbol, map_sub, hΦ_single, norm_sub_rev] using hk
      rcases hball hdist with ⟨k', hk', heq⟩
      rwa [← φ.injective heq]
    · intro h y hy
      rcases hy with ⟨g, hg, rfl⟩
      obtain ⟨ε, hε, hball⟩ := h g hg
      refine ⟨ε, hε, fun u hu => ?_⟩
      have hdist : symbolDist p g (φ.symm u) < ε := by
        change ‖Φ (symbol g - symbol (φ.symm u))‖ < ε
        have h' : dist u (φ g) < ε := hu
        simpa [Subtype.dist_eq, dist_eq_norm, symbol, map_sub, hΦ_single, norm_sub_rev] using h'
      exact ⟨φ.symm u, hball (φ.symm u) hdist, φ.apply_symm_apply u⟩

end Forward

section Backward

private structure CStarData (G : Type*) [Group G] where
  p : RingSeminorm (MonoidAlgebra ℂ G)
  smul_eq : ∀ (z : ℂ) (a : MonoidAlgebra ℂ G), p (z • a) = ‖z‖ * p a
  adj_eq : ∀ a : MonoidAlgebra ℂ G, p (adjoint a) = p a
  cstar_eq : ∀ a : MonoidAlgebra ℂ G, p (adjoint a * a) = p a ^ 2

private structure QAlg {G : Type*} [Group G] (d : CStarData G) where
  val : MonoidAlgebra ℂ G

section QAlgInstances

variable {G : Type*} [Group G] {d : CStarData G}

private lemma qalg_ext {x y : QAlg d} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

private noncomputable instance instZeroQAlg : Zero (QAlg d) := ⟨⟨0⟩⟩
private noncomputable instance instAddQAlg : Add (QAlg d) := ⟨fun x y => ⟨x.val + y.val⟩⟩
private noncomputable instance instNegQAlg : Neg (QAlg d) := ⟨fun x => ⟨-x.val⟩⟩
private noncomputable instance instSubQAlg : Sub (QAlg d) := ⟨fun x y => ⟨x.val - y.val⟩⟩

private noncomputable instance instAddCommGroupQAlg : AddCommGroup (QAlg d) where
  add x y := ⟨x.val + y.val⟩
  add_assoc x y z := qalg_ext (add_assoc x.val y.val z.val)
  zero := ⟨0⟩
  zero_add x := qalg_ext (zero_add x.val)
  add_zero x := qalg_ext (add_zero x.val)
  nsmul := nsmulRec
  neg x := ⟨-x.val⟩
  sub x y := ⟨x.val - y.val⟩
  sub_eq_add_neg x y := qalg_ext (sub_eq_add_neg x.val y.val)
  zsmul := zsmulRec
  neg_add_cancel x := qalg_ext (neg_add_cancel x.val)
  add_comm x y := qalg_ext (add_comm x.val y.val)

private noncomputable instance instRingQAlg : Ring (QAlg d) where
  toAddCommGroup := instAddCommGroupQAlg
  mul x y := ⟨x.val * y.val⟩
  left_distrib x y z := qalg_ext (left_distrib x.val y.val z.val)
  right_distrib x y z := qalg_ext (right_distrib x.val y.val z.val)
  zero_mul x := qalg_ext (zero_mul x.val)
  mul_zero x := qalg_ext (mul_zero x.val)
  mul_assoc x y z := qalg_ext (mul_assoc x.val y.val z.val)
  one := ⟨1⟩
  one_mul x := qalg_ext (one_mul x.val)
  mul_one x := qalg_ext (mul_one x.val)
  natCast n := ⟨n⟩
  natCast_zero := qalg_ext Nat.cast_zero
  natCast_succ n := qalg_ext (Nat.cast_succ n)
  intCast n := ⟨n⟩
  intCast_ofNat n := qalg_ext (Int.cast_natCast n)
  intCast_negSucc n := qalg_ext (Int.cast_negSucc n)

private noncomputable instance instModuleQAlg : Module ℂ (QAlg d) where
  smul z x := ⟨z • x.val⟩
  one_smul x := qalg_ext (one_smul ℂ x.val)
  mul_smul z w x := qalg_ext (mul_smul z w x.val)
  smul_zero z := qalg_ext (smul_zero z)
  smul_add z x y := qalg_ext (smul_add z x.val y.val)
  add_smul z w x := qalg_ext (add_smul z w x.val)
  zero_smul x := qalg_ext (zero_smul ℂ x.val)

private noncomputable instance instStarRingQAlg : StarRing (QAlg d) where
  star x := ⟨adjoint x.val⟩
  star_involutive x := qalg_ext (adjoint_invol x.val)
  star_mul x y := qalg_ext (adjoint_mul x.val y.val)
  star_add x y := qalg_ext (adjoint_add x.val y.val)

private noncomputable instance instStarModuleQAlg : StarModule ℂ (QAlg d) where
  star_smul z x := qalg_ext (adjoint_smul z x.val)

private instance instIsScalarTowerQAlg : IsScalarTower ℂ (QAlg d) (QAlg d) where
  smul_assoc z x y := qalg_ext (smul_mul_assoc z x.val y.val)

private instance instSMulCommClassQAlg : SMulCommClass ℂ (QAlg d) (QAlg d) where
  smul_comm z x y := qalg_ext (mul_smul_comm z x.val y.val).symm

private noncomputable instance instNormQAlg : Norm (QAlg d) where
  norm x := d.p x.val

private noncomputable instance instPseudoMetricQAlg : PseudoMetricSpace (QAlg d) where
  dist x y := d.p (x.val - y.val)
  dist_self x := by simp
  dist_comm x y := by rw [← map_neg_eq_map d.p, neg_sub]
  dist_triangle x y z := by
    have h : x.val - z.val = (x.val - y.val) + (y.val - z.val) := by abel
    rw [h]
    exact map_add_le_add d.p _ _

private noncomputable instance instSeminormedRingQAlg : SeminormedRing (QAlg d) where
  toRing := instRingQAlg
  toNorm := instNormQAlg
  toPseudoMetricSpace := instPseudoMetricQAlg
  dist_eq x y := by
    change d.p (x.val - y.val) = d.p (-x.val + y.val)
    have h : x.val - y.val = -(-x.val + y.val) := by abel
    rw [h, map_neg_eq_map]
  norm_mul_le x y := map_mul_le_mul d.p x.val y.val

private noncomputable instance instNormedSpaceQAlg : NormedSpace ℂ (QAlg d) where
  norm_smul_le z x := (d.smul_eq z x.val).le

private lemma qalg_star_isometry : Isometry (star : QAlg d → QAlg d) := by
  rw [isometry_iff_dist_eq]
  intro x y
  change d.p (adjoint x.val - adjoint y.val) = d.p (x.val - y.val)
  rw [← adjoint_sub, d.adj_eq]

private abbrev CAlg {G : Type*} [Group G] (d : CStarData G) := UniformSpace.Completion (QAlg d)

private noncomputable instance instStarCAlg : Star (CAlg d) :=
  ⟨UniformSpace.Completion.map (star : QAlg d → QAlg d)⟩

private lemma calg_star_coe (x : QAlg d) : star (x : CAlg d) = ((star x : QAlg d) : CAlg d) :=
  UniformSpace.Completion.map_coe (qalg_star_isometry.uniformContinuous) x

private lemma calg_continuous_star : Continuous (star : CAlg d → CAlg d) :=
  UniformSpace.Completion.continuous_map

private noncomputable instance instInvolutiveStarCAlg : InvolutiveStar (CAlg d) where
  star_involutive x := by
    refine UniformSpace.Completion.induction_on x ?_ (fun a => ?_)
    · exact isClosed_eq (calg_continuous_star.comp calg_continuous_star) continuous_id
    · simp [calg_star_coe]

private noncomputable instance instStarMulCAlg : StarMul (CAlg d) where
  star_mul x y := by
    refine UniformSpace.Completion.induction_on₂ x y ?_ (fun a b => ?_)
    · exact isClosed_eq (calg_continuous_star.comp continuous_mul)
        ((calg_continuous_star.comp continuous_snd).mul (calg_continuous_star.comp continuous_fst))
    · simp only [← UniformSpace.Completion.coe_mul, calg_star_coe, star_mul]

private noncomputable instance instStarRingCAlg : StarRing (CAlg d) where
  star_add x y := by
    refine UniformSpace.Completion.induction_on₂ x y ?_ (fun a b => ?_)
    · exact isClosed_eq (calg_continuous_star.comp continuous_add)
        ((calg_continuous_star.comp continuous_fst).add (calg_continuous_star.comp continuous_snd))
    · simp only [← UniformSpace.Completion.coe_add, calg_star_coe, star_add]

private noncomputable instance instStarModuleCAlg : StarModule ℂ (CAlg d) where
  star_smul r x := by
    refine UniformSpace.Completion.induction_on x ?_ (fun a => ?_)
    · exact isClosed_eq (calg_continuous_star.comp (continuous_const_smul r))
        ((continuous_const_smul (star r)).comp calg_continuous_star)
    · simp only [← UniformSpace.Completion.coe_smul, calg_star_coe, star_smul]

private noncomputable instance instAlgebraCAlg : Algebra ℂ (CAlg d) := Algebra.ofModule
  (fun r x y => by
    refine UniformSpace.Completion.induction_on₂ x y ?_ (fun a b => ?_)
    · exact isClosed_eq ((continuous_const_smul r).comp continuous_fst |>.mul continuous_snd)
        ((continuous_const_smul r).comp continuous_mul)
    · simp only [← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_mul, smul_mul_assoc])
  (fun r x y => by
    refine UniformSpace.Completion.induction_on₂ x y ?_ (fun a b => ?_)
    · exact isClosed_eq (continuous_fst.mul ((continuous_const_smul r).comp continuous_snd))
        ((continuous_const_smul r).comp continuous_mul)
    · simp only [← UniformSpace.Completion.coe_smul, ← UniformSpace.Completion.coe_mul, mul_smul_comm])

private noncomputable instance instNormedAlgebraCAlg : NormedAlgebra ℂ (CAlg d) where
  norm_smul_le := norm_smul_le

private noncomputable instance instCStarRingCAlg : CStarRing (CAlg d) := CStarRing.mk fun x => by
  refine UniformSpace.Completion.induction_on x ?_ (fun a => ?_)
  · exact isClosed_le (continuous_norm.mul continuous_norm)
      (continuous_norm.comp (calg_continuous_star.mul continuous_id))
  · simp only [calg_star_coe, ← UniformSpace.Completion.coe_mul, UniformSpace.Completion.norm_coe]
    change d.p a.val * d.p a.val ≤ d.p (adjoint a.val * a.val)
    rw [d.cstar_eq, sq]

private noncomputable instance instCStarAlgebraCAlg : CStarAlgebra (CAlg d) := CStarAlgebra.mk

end QAlgInstances

universe u in
private theorem backward_dir {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    (h : admitsUnitarySeminorm (G := G)) :
    ∃ (A : Type u) (_ : CStarAlgebra A), Nonempty (G ≃ₜ* unitary A) := by
  rcases h with ⟨p, hp_smul, hp_adj, hp_cstar, hp_inj, hp_comp, hp_round, hp_top⟩
  let d : CStarData G := ⟨p, hp_smul, hp_adj, hp_cstar⟩
  let A := CAlg d
  let emb (g : G) : QAlg d := ⟨symbol g⟩
  let toU (g : G) : unitary A :=
    ⟨(emb g : A),
      by
        rw [calg_star_coe, ← UniformSpace.Completion.coe_mul]
        have heq : star (emb g) * emb g = 1 := qalg_ext (by
          change adjoint (symbol g) * symbol g = 1
          rw [adjoint_symbol, ← symbol_mul, inv_mul_cancel, symbol_one])
        rw [heq]; rfl,
      by
        rw [calg_star_coe, ← UniformSpace.Completion.coe_mul]
        have heq : emb g * star (emb g) = 1 := qalg_ext (by
          change symbol g * adjoint (symbol g) = 1
          rw [adjoint_symbol, ← symbol_mul, mul_inv_cancel, symbol_one])
        rw [heq]; rfl⟩
  have htoU_mul : ∀ g h : G, toU (g * h) = toU g * toU h := fun g h => by
    apply Subtype.ext
    change ((emb (g * h) : QAlg d) : A) = ((emb g : QAlg d) : A) * ((emb h : QAlg d) : A)
    rw [← UniformSpace.Completion.coe_mul]
    congr 1
    exact qalg_ext (symbol_mul g h)
  have hdist_eq : ∀ g h : G, dist (toU g) (toU h) = symbolDist p g h := fun g h => by
    rw [Subtype.dist_eq, dist_eq_norm]
    change ‖((emb g : QAlg d) : A) - ((emb h : QAlg d) : A)‖ = p (symbol g - symbol h)
    rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
    rfl
  have hinj : Function.Injective toU := fun g h heq => by
    have h0 : dist (toU g) (toU h) = 0 := by rw [heq, dist_self]
    rw [hdist_eq] at h0
    exact hp_inj g h h0
  have hsurj : Function.Surjective toU := fun u => by
    have hstep : ∀ n : ℕ, ∃ g : G, dist (toU g).val u.val < (1 : ℝ) / ((n : ℝ) + 1) := by
      intro n
      have hpos : (0 : ℝ) < 1 / (2 * ((n : ℝ) + 1)) := by positivity
      obtain ⟨η, hη, hround⟩ := hp_round _ hpos
      let δ := min (1 / 2 : ℝ) (min (η / 4) (1 / (2 * ((n : ℝ) + 1))))
      have hδ : 0 < δ := lt_min (by norm_num) (lt_min (by linarith) hpos)
      have hdense : DenseRange ((↑) : QAlg d → A) := UniformSpace.Completion.denseRange_coe
      obtain ⟨q, hq⟩ := Metric.denseRange_iff.mp hdense u.val δ hδ
      have hq_norm : ‖(q : A) - u.val‖ < δ := by simpa [dist_eq_norm, norm_sub_rev] using hq
      have hu_le : ‖u.val‖ ≤ 1 := by
        have h := CStarRing.norm_star_mul_self (x := u.val)
        rw [u.2.1] at h
        have h1 : ‖(1 : A)‖ ≤ 1 := norm_one_le_one_of_cstar
        nlinarith [norm_nonneg u.val]
      have hq_le : ‖(q : A)‖ ≤ 3 / 2 := by
        calc ‖(q : A)‖ = ‖(q : A) - u.val + u.val‖ := by rw [sub_add_cancel]
          _ ≤ ‖(q : A) - u.val‖ + ‖u.val‖ := norm_add_le _ _
          _ ≤ δ + 1 := add_le_add hq_norm.le hu_le
          _ ≤ 1 / 2 + 1 := add_le_add (min_le_left _ _) le_rfl
          _ = 3 / 2 := by norm_num
      have hl : p (adjoint q.val * q.val - 1) < η := by
        have h_eq : p (adjoint q.val * q.val - 1) = ‖star (q : A) * (q : A) - 1‖ := by
          rw [calg_star_coe, ← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_one,
            ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
          rfl
        rw [h_eq]
        have hdiff : star (q : A) * (q : A) - 1 =
            star (q : A) * ((q : A) - u.val) + (star (q : A) - star u.val) * u.val := by
          calc star (q : A) * (q : A) - 1
              = star (q : A) * (q : A) - star u.val * u.val := by rw [u.2.1]
            _ = star (q : A) * ((q : A) - u.val) + (star (q : A) - star u.val) * u.val := by
              rw [mul_sub, sub_mul]; abel
        calc ‖star (q : A) * (q : A) - 1‖
            = ‖star (q : A) * ((q : A) - u.val) + (star (q : A) - star u.val) * u.val‖ := by rw [hdiff]
          _ ≤ ‖star (q : A) * ((q : A) - u.val)‖ + ‖(star (q : A) - star u.val) * u.val‖ := norm_add_le _ _
          _ ≤ ‖star (q : A)‖ * ‖(q : A) - u.val‖ + ‖star ((q : A) - u.val)‖ * ‖u.val‖ := by
              rw [← star_sub]; exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = ‖(q : A)‖ * ‖(q : A) - u.val‖ + ‖(q : A) - u.val‖ * ‖u.val‖ := by
              rw [norm_star, norm_star]
          _ ≤ (3 / 2) * δ + δ * 1 := by
              nlinarith [norm_nonneg ((q : A) - u.val), norm_nonneg (q : A), norm_nonneg u.val]
          _ = (5 / 2) * δ := by ring
          _ ≤ (5 / 2) * (η / 4) := by
              have : δ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
              linarith
          _ < η := by linarith
      have hr : p (q.val * adjoint q.val - 1) < η := by
        have h_eq : p (q.val * adjoint q.val - 1) = ‖(q : A) * star (q : A) - 1‖ := by
          rw [calg_star_coe, ← UniformSpace.Completion.coe_mul, ← UniformSpace.Completion.coe_one,
            ← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
          rfl
        rw [h_eq]
        have hdiff : (q : A) * star (q : A) - 1 =
            ((q : A) - u.val) * star (q : A) + u.val * (star (q : A) - star u.val) := by
          calc (q : A) * star (q : A) - 1
              = (q : A) * star (q : A) - u.val * star u.val := by rw [u.2.2]
            _ = ((q : A) - u.val) * star (q : A) + u.val * (star (q : A) - star u.val) := by
              rw [sub_mul, mul_sub]; abel
        calc ‖(q : A) * star (q : A) - 1‖
            = ‖((q : A) - u.val) * star (q : A) + u.val * (star (q : A) - star u.val)‖ := by rw [hdiff]
          _ ≤ ‖((q : A) - u.val) * star (q : A)‖ + ‖u.val * (star (q : A) - star u.val)‖ := norm_add_le _ _
          _ ≤ ‖(q : A) - u.val‖ * ‖star (q : A)‖ + ‖u.val‖ * ‖star ((q : A) - u.val)‖ := by
              rw [← star_sub]; exact add_le_add (norm_mul_le _ _) (norm_mul_le _ _)
          _ = ‖(q : A) - u.val‖ * ‖(q : A)‖ + ‖u.val‖ * ‖(q : A) - u.val‖ := by
              rw [norm_star, norm_star]
          _ ≤ δ * (3 / 2) + 1 * δ := by
              nlinarith [norm_nonneg ((q : A) - u.val), norm_nonneg (q : A), norm_nonneg u.val]
          _ = (5 / 2) * δ := by ring
          _ ≤ (5 / 2) * (η / 4) := by
              have : δ ≤ η / 4 := (min_le_right _ _).trans (min_le_left _ _)
              linarith
          _ < η := by linarith
      obtain ⟨g, hg⟩ := hround q.val hl hr
      refine ⟨g, ?_⟩
      have hqg : dist (toU g).val (q : A) < 1 / (2 * ((n : ℝ) + 1)) := by
        rw [dist_eq_norm, norm_sub_rev]
        change ‖(q : A) - ((emb g : QAlg d) : A)‖ < _
        rw [← UniformSpace.Completion.coe_sub, UniformSpace.Completion.norm_coe]
        exact hg
      have hq' : dist (q : A) u.val < δ := by rwa [dist_comm]
      calc dist (toU g).val u.val ≤ dist (toU g).val (q : A) + dist (q : A) u.val := dist_triangle _ _ _
        _ < 1 / (2 * ((n : ℝ) + 1)) + δ := add_lt_add hqg hq'
        _ ≤ 1 / (2 * ((n : ℝ) + 1)) + 1 / (2 * ((n : ℝ) + 1)) := by
            have : δ ≤ 1 / (2 * ((n : ℝ) + 1)) := (min_le_right _ _).trans (min_le_right _ _)
            linarith
        _ = 1 / ((n : ℝ) + 1) := by field_simp; ring
    choose s hs using hstep
    have hs_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ m ≥ N, ∀ n ≥ N, symbolDist p (s m) (s n) < ε := by
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt (by linarith : 0 < ε / 2)
      refine ⟨N, fun m hm n hn => ?_⟩
      rw [← hdist_eq, Subtype.dist_eq]
      have hm1 : 1 / ((m : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      have hn1 : 1 / ((n : ℝ) + 1) ≤ 1 / ((N : ℝ) + 1) := by gcongr
      calc dist (toU (s m)).val (toU (s n)).val
          ≤ dist (toU (s m)).val u.val + dist (toU (s n)).val u.val := dist_triangle_right _ _ _
        _ < 1 / ((m : ℝ) + 1) + 1 / ((n : ℝ) + 1) := add_lt_add (hs m) (hs n)
        _ ≤ 1 / ((N : ℝ) + 1) + 1 / ((N : ℝ) + 1) := add_le_add hm1 hn1
        _ < ε / 2 + ε / 2 := add_lt_add hN hN
        _ = ε := add_halves ε
    obtain ⟨g, hg⟩ := hp_comp s hs_cauchy
    refine ⟨g, Subtype.ext ?_⟩
    apply eq_of_dist_eq_zero
    apply le_antisymm _ dist_nonneg
    apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    obtain ⟨N1, hN1⟩ := hg (ε / 2) (half_pos hε)
    obtain ⟨N2, hN2⟩ := exists_nat_one_div_lt (half_pos hε)
    let N := max N1 N2
    have h1 : dist (toU g).val (toU (s N)).val < ε / 2 := by
      rw [dist_comm, ← Subtype.dist_eq, hdist_eq]
      exact hN1 N (le_max_left _ _)
    have h2 : dist (toU (s N)).val u.val < ε / 2 := by
      have hN_le : 1 / ((N : ℝ) + 1) ≤ 1 / ((N2 : ℝ) + 1) := by
        gcongr; exact le_max_right _ _
      linarith [hs N, hN2]
    exact (dist_triangle _ _ _).trans_lt (by linarith) |>.le
  have htoU_one : toU 1 = 1 := by
    apply Subtype.ext
    change ((emb 1 : QAlg d) : A) = (1 : A)
    rw [← UniformSpace.Completion.coe_one]
    congr 1
  let fHom : G →* unitary A :=
    { toFun := toU, map_one' := htoU_one, map_mul' := htoU_mul }
  let e : G ≃* unitary A :=
    MulEquiv.ofBijective fHom ⟨hinj, hsurj⟩
  have he_cont : Continuous e := by
    rw [continuous_def]
    intro U hU
    rw [hp_top]
    intro g hg
    rw [Metric.isOpen_iff] at hU
    obtain ⟨ε, hε, hball⟩ := hU (e g) hg
    refine ⟨ε, hε, fun k hk => hball ?_⟩
    change dist (toU k) (toU g) < ε
    rw [dist_comm, hdist_eq]
    exact hk
  have he_symm_cont : Continuous e.symm := by
    rw [continuous_def]
    intro S hS
    rw [Metric.isOpen_iff]
    intro u hu
    rw [hp_top] at hS
    obtain ⟨ε, hε, hball⟩ := hS (e.symm u) hu
    refine ⟨ε, hε, fun v hv => ?_⟩
    have hdist : symbolDist p (e.symm u) (e.symm v) < ε := by
      rw [← hdist_eq]
      change dist (e (e.symm u)) (e (e.symm v)) < ε
      rw [e.apply_symm_apply, e.apply_symm_apply]
      first | exact hv | (rw [dist_comm]; exact hv)
    exact hball (e.symm v) hdist
  let φ : G ≃ₜ* unitary A :=
    { toMulEquiv := e
      continuous_toFun := he_cont
      continuous_invFun := he_symm_cont }
  exact ⟨A, inferInstance, ⟨φ⟩⟩

end Backward

end OMA.P_mo_153578

/-- A topological group `G` is topologically isomorphic to the unitary group of a unital
complex `C*`-algebra iff `MonoidAlgebra ℂ G` admits a `C*`-seminorm generating `G`'s topology,
separating group elements, complete on group elements, and satisfying unitary rounding. -/
theorem OMA.solution : type_of% @OMA.S_mo_153578.main := by
  intro G _ _ _
  constructor
  · rintro ⟨A, _, ⟨φ⟩⟩
    exact OMA.P_mo_153578.forward_dir A φ
  · exact OMA.P_mo_153578.backward_dir
