import OMAStatements.S_mo_101602

-- Problem: Is the diagonal morphism a strong immersion?
-- Upstream: formal-conjectures statements/mo-101602.lean (declaration OMA.S_mo_101602.main)
-- Credit: @JJYYY-JJY

/-!
Glue two equal affine schemes over disjoint principal opens. The gluing uses the identity on
D(t) and sign reversal of the square-zero coordinate on each D(eₙ). The coordinate opens D(eₙ)
are jointly schematically dense because a polynomial divisible by arbitrarily high powers of t
is zero. Consequently any closed factor of the diagonal contains the full sign graph. A
square-zero test point on D(t) lies on the diagonal after reduction, so an open factor would
have to contain the test point of the sign graph itself. The two projections of that point
differ on the square-zero coordinate.
-/

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped Function

universe u

namespace NonStrongDiagonal

noncomputable section

private abbrev K : Type u := ULift.{u} ℚ

private abbrev Poly := Polynomial K.{u}

private def powerIdeal (n : ℕ) : Ideal Poly.{u} :=
  Ideal.span {Polynomial.X ^ (n + 1)}

private abbrev Trunc (n : ℕ) := Poly.{u} ⧸ powerIdeal.{u} n

local instance (n : ℕ) : CommRing (Trunc.{u} n) := Ideal.Quotient.commRing (powerIdeal.{u} n)

private def trunc (n : ℕ) : Poly.{u} →+* Trunc.{u} n := Ideal.Quotient.mk (powerIdeal.{u} n)

/-- Eventually a tuple of truncated polynomials comes from one polynomial. -/
private def polynomialTail : Subring (Poly.{u} × ((n : ℕ) → Trunc.{u} n)) where
  carrier := {a | ∃ N, ∀ n ≥ N, a.2 n = trunc.{u} n a.1}
  zero_mem' := ⟨0, fun n _ ↦ (map_zero (trunc.{u} n)).symm⟩
  one_mem' := ⟨0, fun n _ ↦ (map_one (trunc.{u} n)).symm⟩
  add_mem' := by
    rintro a b ⟨M, ha⟩ ⟨N, hb⟩
    refine ⟨max M N, fun n hn ↦ ?_⟩
    change a.2 n + b.2 n = trunc.{u} n (a.1 + b.1)
    rw [map_add, ha n ((le_max_left _ _).trans hn), hb n ((le_max_right _ _).trans hn)]
  mul_mem' := by
    rintro a b ⟨M, ha⟩ ⟨N, hb⟩
    refine ⟨max M N, fun n hn ↦ ?_⟩
    change a.2 n * b.2 n = trunc.{u} n (a.1 * b.1)
    rw [map_mul, ha n ((le_max_left _ _).trans hn), hb n ((le_max_right _ _).trans hn)]
  neg_mem' := by
    rintro a ⟨N, ha⟩
    refine ⟨N, fun n hn ↦ ?_⟩
    change -a.2 n = trunc.{u} n (-a.1)
    rw [map_neg, ha n hn]

private abbrev R := ↥polynomialTail.{u}

local instance : CommRing R.{u} := Subring.toCommRing polynomialTail.{u}

private def polynomialPart : R.{u} →+* Poly.{u} where
  toFun a := a.val.1
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def coord (n : ℕ) : R.{u} →+* Trunc.{u} n where
  toFun a := a.val.2 n
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

private def t : R.{u} := ⟨⟨Polynomial.X, fun n ↦ trunc.{u} n Polynomial.X⟩, ⟨0, fun _ _ ↦ rfl⟩⟩

private def e (n : ℕ) : R.{u} :=
  ⟨⟨0, Function.update (fun j ↦ (0 : Trunc.{u} j)) n 1⟩, by
    refine ⟨n + 1, fun j hj ↦ ?_⟩
    have hne : j ≠ n := by omega
    change Function.update (fun j ↦ (0 : Trunc.{u} j)) n 1 j = trunc.{u} j 0
    rw [Function.update_of_ne hne, map_zero]⟩

private lemma coord_e_same (n : ℕ) : coord.{u} n (e.{u} n) = 1 := by
  change Function.update (fun j ↦ (0 : Trunc.{u} j)) n 1 n = 1
  exact Function.update_self n 1 _

private lemma coord_e_ne {n j : ℕ} (hne : n ≠ j) : coord.{u} n (e.{u} j) = 0 := by
  change Function.update (fun k ↦ (0 : Trunc.{u} k)) j 1 n = 0
  exact Function.update_of_ne hne _ _

private lemma coord_eq_zero {a : R.{u}} (h : ∀ n, coord.{u} n a = 0) : a = 0 := by
  obtain ⟨N, hN⟩ := a.property
  have hpol : a.val.1 = 0 := by
    by_contra hne
    let n := max N a.val.1.natDegree
    have hz : trunc.{u} n a.val.1 = 0 := (hN n (le_max_left _ _)).symm.trans (h n)
    have hd : (Polynomial.X : Poly.{u}) ^ (n + 1) ∣ a.val.1 :=
      Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp hz)
    have hle := Polynomial.natDegree_le_of_dvd hd hne
    rw [Polynomial.natDegree_X_pow] at hle
    exact (Nat.not_succ_le_self n) (hle.trans (le_max_right _ _))
  apply Subtype.ext
  exact Prod.ext hpol (funext h)

private lemma e_mul_e {n j : ℕ} (hne : n ≠ j) : e.{u} n * e.{u} j = 0 := by
  apply coord_eq_zero.{u}
  intro k
  rw [map_mul]
  by_cases hkn : k = n
  · subst k
    rw [coord_e_ne.{u} hne]
    exact mul_zero _
  · rw [coord_e_ne.{u} hkn]
    exact zero_mul _

private lemma t_mul_e_pow (n : ℕ) : (t.{u} * e.{u} n) ^ (n + 1) = 0 := by
  apply coord_eq_zero.{u}
  intro j
  rw [map_pow, map_mul]
  by_cases h : j = n
  · subst j
    rw [coord_e_same.{u}, mul_one ((coord.{u} n) t.{u})]
    change trunc.{u} n Polynomial.X ^ (n + 1) = 0
    rw [← map_pow]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (by simp))
  · rw [coord_e_ne.{u} h, mul_zero ((coord.{u} j) t.{u})]
    exact zero_pow (Nat.succ_ne_zero n)

private abbrev Dual (B : Type u) := TrivSqZeroExt B B

local instance (B : Type u) [CommRing B] : IsCentralScalar B B where
  op_smul_eq_smul x y := mul_comm y x

private def dualMap {B C : Type u} [CommRing B] [CommRing C] (f : B →+* C) :
    Dual B →+* Dual C where
  toFun x := ⟨f x.fst, f x.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · exact map_add f x.fst y.fst
    · exact map_add f x.snd y.snd
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · exact map_mul f x.fst y.fst
    · change f (x.fst * y.snd + x.snd * y.fst) = f x.fst * f y.snd + f x.snd * f y.fst
      rw [map_add, map_mul, map_mul]

private lemma dualCoord_eq_zero {a : Dual R.{u}}
    (h : ∀ n, dualMap (B := R.{u}) (C := Trunc.{u} n) (coord.{u} n) a = 0) : a = 0 := by
  apply TrivSqZeroExt.ext
  · exact coord_eq_zero.{u} fun n ↦ congrArg TrivSqZeroExt.fst (h n)
  · exact coord_eq_zero.{u} fun n ↦ congrArg TrivSqZeroExt.snd (h n)

private def sign (B : Type u) [CommRing B] : Dual B →+* Dual B where
  toFun x := ⟨x.fst, -x.snd⟩
  map_zero' := by ext <;> simp
  map_one' := by ext <;> simp
  map_add' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · exact neg_add x.snd y.snd
  map_mul' x y := by
    apply TrivSqZeroExt.ext
    · rfl
    · change -(x.fst * y.snd + x.snd * y.fst) = x.fst * -y.snd + -x.snd * y.fst
      rw [neg_add, mul_neg, neg_mul]

private lemma sign_comp_sign (B : Type u) [CommRing B] : (sign B).comp (sign B) = RingHom.id _ := by
  apply RingHom.ext
  intro x
  apply TrivSqZeroExt.ext
  · rfl
  · exact neg_neg x.snd

private def evalAtOne : R.{u} →+* K.{u} := (Polynomial.evalRingHom 1).comp polynomialPart.{u}

private lemma evalAtOne_t : evalAtOne.{u} t.{u} = 1 := Polynomial.eval_X

private abbrev affine (B : Type u) [CommRing B] : Scheme.{u} := Spec (CommRingCat.of B)

private abbrev specMap {B C : Type u} [CommRing B] [CommRing C] (f : B →+* C) :
    affine C ⟶ affine B := Spec.map (CommRingCat.ofHom f)

/-- A jointly injective family of coordinate maps detects the whole closed subscheme. -/
private lemma closedLiftFromCoordinates
    {B : Type u} [CommRing B] {D : ℕ → Type u} [∀ n, CommRing (D n)]
    (φ : ∀ n, B →+* D n) (joint : ∀ b, (∀ n, φ n b = 0) → b = 0)
    {Y C : Scheme.{u}} (g : affine B ⟶ Y) (i : C ⟶ Y) [IsClosedImmersion i]
    (chart : ∀ n, ∃ d : affine (D n) ⟶ C, d ≫ i = specMap (φ n) ≫ g) :
    ∃ lift : affine B ⟶ C, lift ≫ i = g := by
  let p := pullback.fst g i
  have hp : IsClosedImmersion p := by dsimp [p]; infer_instance
  obtain ⟨I, e, he⟩ := IsClosedImmersion.Spec_iff.mp hp
  have hI : I = ⊥ := by
    apply le_antisymm _ bot_le
    intro b hb
    apply Ideal.mem_bot.mpr
    apply joint
    intro n
    obtain ⟨d, hd⟩ := chart n
    let q := pullback.lift (specMap (φ n)) d hd.symm
    obtain ⟨ψ, hψ⟩ := Spec.map_surjective (q ≫ e.hom)
    have hc : CommRingCat.ofHom (Ideal.Quotient.mk I) ≫ ψ = CommRingCat.ofHom (φ n) := by
      apply Spec.map_injective
      rw [Spec.map_comp, hψ, Category.assoc, ← he]
      exact pullback.lift_fst _ _ _
    have h := congrArg (fun f : CommRingCat.of B ⟶ CommRingCat.of (D n) ↦ f.hom b) hc
    change ψ.hom (Ideal.Quotient.mk I b) = φ n b at h
    rw [Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero] at h
    exact h.symm
  subst I
  let s := specMap (RingEquiv.quotientBot B).toRingHom ≫ e.inv
  have hs : s ≫ p = 𝟙 _ := by
    rw [he]
    dsimp only [s]
    rw [Category.assoc, Iso.inv_hom_id_assoc, ← Spec.map_comp]
    have hi : CommRingCat.ofHom (Ideal.Quotient.mk (⊥ : Ideal B)) ≫
        CommRingCat.ofHom (RingEquiv.quotientBot B).toRingHom = 𝟙 (CommRingCat.of B) := by
      ext b
      exact RingEquiv.quotientBot_mk b
    rw [hi, Spec.map_id]
  refine ⟨s ≫ pullback.snd g i, ?_⟩
  rw [Category.assoc, ← pullback.condition, ← Category.assoc]
  change (s ≫ p) ≫ g = g
  rw [hs, Category.id_comp]

private abbrev U : Scheme.{u} := affine (Dual R.{u})

private def σ : U.{u} ⟶ U.{u} := specMap (sign R.{u})

private lemma σ_sq : σ.{u} ≫ σ.{u} = 𝟙 U.{u} := by
  rw [σ, ← Spec.map_comp, ← CommRingCat.ofHom_comp, sign_comp_sign]
  exact Spec.map_id _

private instance : IsIso σ.{u} := ⟨⟨σ.{u}, σ_sq.{u}, σ_sq.{u}⟩⟩

private def firstFactor (B : Type u) [CommRing B] : Dual B →+* B :=
  (TrivSqZeroExt.fstHom B B B).toRingHom

private lemma firstFactor_surj (B : Type u) [CommRing B] :
    Function.Surjective (specMap (firstFactor B)) := by
  change Function.Surjective (PrimeSpectrum.comap (firstFactor B))
  apply (PrimeSpectrum.isHomeomorph_comap _ ?_ ?_).surjective
  · intro x
    exact ⟨1, by decide, TrivSqZeroExt.inl x, by change x = x ^ 1; simp⟩
  · intro x hx
    apply mem_nilradical.mpr
    refine ⟨2, ?_⟩
    have hzero : x.fst = 0 := hx
    have hinr : x = TrivSqZeroExt.inr x.snd := TrivSqZeroExt.ext hzero rfl
    rw [hinr, pow_two, TrivSqZeroExt.inr_mul_inr]

private lemma σ_points (x : U.{u}) : σ.{u} x = x := by
  obtain ⟨y, rfl⟩ := firstFactor_surj R.{u} x
  have h : specMap (firstFactor R.{u}) ≫ σ.{u} = specMap (firstFactor R.{u}) := by
    rw [σ, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
    rfl
  exact congrArg (fun f : affine R.{u} ⟶ U.{u} ↦ f y) h

private def overlapElement : Option ℕ → Dual R.{u}
  | none => TrivSqZeroExt.inl t.{u}
  | some n => TrivSqZeroExt.inl (e.{u} n)

private abbrev awayScheme {B : Type u} [CommRing B] (x : B) : Scheme.{u} :=
  affine (Localization.Away x)

private def awayArrow {B : Type u} [CommRing B] (x : B) : awayScheme x ⟶ affine B :=
  specMap (algebraMap B (Localization.Away x))

private abbrev chart (j : Option ℕ) := awayScheme (overlapElement.{u} j)

private abbrev α (j : Option ℕ) : chart.{u} j ⟶ U.{u} := awayArrow (overlapElement.{u} j)

private instance {B : Type u} [CommRing B] (x : B) : IsOpenImmersion (awayArrow x) := by
  unfold awayArrow
  infer_instance

private def β (j : Option ℕ) : chart.{u} j ⟶ U.{u} :=
  match j with
  | none => α.{u} none
  | some n => α.{u} (some n) ≫ σ.{u}

private instance (j : Option ℕ) : IsOpenImmersion (β.{u} j) := by
  cases j <;> unfold β <;> infer_instance

private lemma awayRange {B : Type u} [CommRing B] (x : B) :
    Set.range (awayArrow x) = (PrimeSpectrum.basicOpen x).1 := by
  exact congrArg SetLike.coe (Scheme.Hom.opensRange_localizationAway (R := CommRingCat.of B) x)

private lemma betaRange (j : Option ℕ) : Set.range (β.{u} j) = Set.range (α.{u} j) := by
  cases j with
  | none => rfl
  | some n =>
    have h : (β.{u} (some n) : chart.{u} (some n) → U.{u}) = α.{u} (some n) :=
      funext fun x ↦ σ_points.{u} (α.{u} (some n) x)
    exact congrArg Set.range h

private lemma inl_mul_pow_eq_zero {B : Type u} [CommRing B] {x y : B} {n : ℕ}
    (h : (x * y) ^ n = 0) : ((TrivSqZeroExt.inl x : Dual B) * TrivSqZeroExt.inl y) ^ n = 0 := by
  change ((TrivSqZeroExt.inlHom B B) x * (TrivSqZeroExt.inlHom B B) y) ^ n = 0
  rw [← map_mul, ← map_pow, h, map_zero]

private lemma overlapElement_mul_nil {i j : Option ℕ} (hij : i ≠ j) :
    IsNilpotent (overlapElement.{u} i * overlapElement.{u} j) := by
  have ht (n : ℕ) : IsNilpotent (overlapElement.{u} none * overlapElement.{u} (some n)) := by
    exact ⟨n + 1, inl_mul_pow_eq_zero (B := R.{u}) (t_mul_e_pow.{u} n)⟩
  cases i with
  | none =>
    cases j with
    | none => exact (hij rfl).elim
    | some n => exact ht n
  | some n =>
    cases j with
    | none => exact (mul_comm (overlapElement.{u} none) (overlapElement.{u} (some n))) ▸ ht n
    | some m =>
      have hnm : n ≠ m := fun h ↦ hij (congrArg some h)
      exact ⟨1, inl_mul_pow_eq_zero (x := e.{u} n) (y := e.{u} m) (n := 1)
        ((pow_one _).trans (e_mul_e.{u} hnm))⟩

private lemma awayRangesDisjoint {B : Type u} [CommRing B] {x y : B} (h : IsNilpotent (x * y)) :
    Disjoint (Set.range (awayArrow x)) (Set.range (awayArrow y)) := by
  have hd : Disjoint (PrimeSpectrum.basicOpen x) (PrimeSpectrum.basicOpen y) := by
    rw [disjoint_iff, ← PrimeSpectrum.basicOpen_mul]
    obtain ⟨n, hn⟩ := h
    have hn0 : 0 < n + 1 := Nat.succ_pos n
    rw [← PrimeSpectrum.basicOpen_pow _ _ hn0, pow_succ, hn, zero_mul]
    simp
  rw [awayRange, awayRange]
  exact TopologicalSpace.Opens.coe_disjoint.mpr hd

private lemma alphaRangesDisjoint : Pairwise (Disjoint on (fun j ↦ Set.range (α.{u} j))) := by
  intro i j hij
  exact awayRangesDisjoint (B := Dual R.{u}) (x := overlapElement.{u} i) (y := overlapElement.{u} j)
    (overlapElement_mul_nil.{u} hij)

private def leftGluing : (∐ chart.{u}) ⟶ U.{u} := Sigma.desc α.{u}
private def rightGluing : (∐ chart.{u}) ⟶ U.{u} := Sigma.desc β.{u}

private instance : IsOpenImmersion leftGluing.{u} :=
  isOpenImmersion_sigmaDesc chart.{u} α.{u} alphaRangesDisjoint.{u}

private instance : IsOpenImmersion rightGluing.{u} :=
  isOpenImmersion_sigmaDesc chart.{u} β.{u} (fun i j hij ↦ by
    change Disjoint (Set.range (β.{u} i)) (Set.range (β.{u} j))
    rw [betaRange.{u}, betaRange.{u}]
    exact alphaRangesDisjoint.{u} hij)

private abbrev X : Scheme.{u} := pushout leftGluing.{u} rightGluing.{u}

private abbrev left : U.{u} ⟶ X.{u} := pushout.inl leftGluing.{u} rightGluing.{u}
private abbrev right : U.{u} ⟶ X.{u} := pushout.inr leftGluing.{u} rightGluing.{u}

private instance : IsOpenImmersion right.{u} := by
  change IsOpenImmersion (colimit.ι (span leftGluing.{u} rightGluing.{u}) WalkingSpan.right)
  infer_instance

private lemma glued (j : Option ℕ) : α.{u} j ≫ left.{u} = β.{u} j ≫ right.{u} := by
  have hl : Sigma.ι chart.{u} j ≫ leftGluing.{u} = α.{u} j := Sigma.ι_desc α.{u} j
  have hr : Sigma.ι chart.{u} j ≫ rightGluing.{u} = β.{u} j := Sigma.ι_desc β.{u} j
  have h := Sigma.ι chart.{u} j ≫= pushout.condition (f := leftGluing.{u}) (g := rightGluing.{u})
  have hh : Sigma.ι chart.{u} j ≫ leftGluing.{u} ≫ left.{u} = Sigma.ι chart.{u} j ≫ rightGluing.{u} ≫ right.{u} := h
  rw [← Category.assoc, hl, ← Category.assoc, hr] at hh
  exact hh

private lemma factorsChart {B C : Type u} [CommRing B] [CommRing C] (f : B →+* C)
    (x : B) (h : IsUnit (f x)) :
    ∃ f' : affine C ⟶ awayScheme x, f' ≫ awayArrow x = specMap f := by
  let f' : Localization.Away x →+* C := IsLocalization.Away.lift x h
  refine ⟨specMap f', ?_⟩
  rw [awayArrow, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  exact congrArg specMap (IsLocalization.Away.lift_comp x h)

private def test : affine (Dual K.{u}) ⟶ U.{u} := specMap (dualMap evalAtOne.{u})
private def testRed : affine K.{u} ⟶ affine (Dual K.{u}) := specMap (firstFactor K.{u})

private lemma testRed_fixed : testRed.{u} ≫ test.{u} ≫ σ.{u} = testRed.{u} ≫ test.{u} := by
  rw [testRed, test, σ, ← Spec.map_comp, ← Spec.map_comp, ← Spec.map_comp,
    ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp, ← CommRingCat.ofHom_comp]
  rfl

private lemma test_ne : test.{u} ≠ test.{u} ≫ σ.{u} := by
  intro h
  rw [test, σ, ← Spec.map_comp, ← CommRingCat.ofHom_comp] at h
  have hh := Spec.map_injective h
  have heq := congrArg (fun g : CommRingCat.of (Dual R.{u}) ⟶ CommRingCat.of (Dual K.{u}) ↦
    (g.hom (TrivSqZeroExt.inr (1 : R.{u}))).snd) hh
  change evalAtOne.{u} 1 = evalAtOne.{u} (-1) at heq
  rw [map_neg, map_one] at heq
  have absurd : (1 : ℚ) = -1 := congrArg ULift.down heq
  norm_num at absurd

private lemma test_glued : test.{u} ≫ left.{u} = test.{u} ≫ right.{u} := by
  have ht : (dualMap evalAtOne.{u}) (overlapElement.{u} none) = 1 := by
    apply TrivSqZeroExt.ext
    · exact evalAtOne_t.{u}
    · exact map_zero evalAtOne.{u}
  obtain ⟨f', hf'⟩ := factorsChart (dualMap evalAtOne.{u}) (overlapElement.{u} none)
    (by rw [ht]; exact isUnit_one)
  rw [test, ← hf', Category.assoc, Category.assoc]
  exact congrArg (fun f ↦ f' ≫ f) (glued.{u} none)

private abbrev Y : Scheme.{u} := pullback (terminal.from X.{u}) (terminal.from X.{u})
private abbrev diagonal : X.{u} ⟶ Y.{u} := pullback.diagonal (terminal.from X.{u})

private def graph : U.{u} ⟶ Y.{u} := pullback.lift left.{u} (σ.{u} ≫ right.{u}) (terminal.hom_ext _ _)

private lemma graph_fst : graph.{u} ≫ pullback.fst (terminal.from X.{u}) (terminal.from X.{u}) = left.{u} :=
  pullback.lift_fst _ _ _

private lemma graph_snd : graph.{u} ≫ pullback.snd (terminal.from X.{u}) (terminal.from X.{u}) = σ.{u} ≫ right.{u} :=
  pullback.lift_snd _ _ _

private lemma graph_eq_diagonal {S : Scheme.{u}} (a : S ⟶ U.{u})
    (ha : a ≫ left.{u} = a ≫ σ.{u} ≫ right.{u}) : a ≫ graph.{u} = a ≫ left.{u} ≫ diagonal.{u} := by
  apply pullback.hom_ext
  · simp only [Category.assoc, graph_fst.{u}, pullback.diagonal_fst, Category.comp_id]
  · simpa only [Category.assoc, graph_snd.{u}, pullback.diagonal_snd, Category.comp_id] using ha.symm

private def coordinateChart (n : ℕ) : affine (Dual (Trunc.{u} n)) ⟶ U.{u} :=
  specMap (B := Dual R.{u}) (C := Dual (Trunc.{u} n)) (dualMap (coord.{u} n))

private lemma coordinate_factors (n : ℕ) :
    ∃ a : affine (Dual (Trunc.{u} n)) ⟶ chart.{u} (some n),
      a ≫ α.{u} (some n) = coordinateChart.{u} n := by
  have hun : (dualMap (coord.{u} n)) (overlapElement.{u} (some n)) = 1 := by
    apply TrivSqZeroExt.ext
    · exact coord_e_same.{u} n
    · exact map_zero (coord.{u} n)
  exact factorsChart (B := Dual R.{u}) (C := Dual (Trunc.{u} n))
    (dualMap (coord.{u} n)) (overlapElement.{u} (some n)) (hun.symm ▸ isUnit_one)

private lemma comp_gluing {D : Type*} [Category* D] {A B C Z : D}
    {p : A ⟶ B} {q : B ⟶ C} {r : A ⟶ C} {a b : C ⟶ Z} {s : C ⟶ C}
    (h : p ≫ q = r) (eq : q ≫ a = q ≫ s ≫ b) : r ≫ a = r ≫ s ≫ b := by
  rw [← h]
  simpa only [Category.assoc] using congrArg (p ≫ ·) eq

private lemma glued_some (n : ℕ) :
    α.{u} (some n) ≫ left.{u} = α.{u} (some n) ≫ σ.{u} ≫ right.{u} := by
  simpa only [β, Category.assoc] using glued.{u} (some n)

private lemma coordinate_graph (n : ℕ) :
    coordinateChart.{u} n ≫ graph.{u} = coordinateChart.{u} n ≫ left.{u} ≫ diagonal.{u} := by
  obtain ⟨a, ha⟩ := coordinate_factors.{u} n
  have h : coordinateChart.{u} n ≫ left.{u} = coordinateChart.{u} n ≫ σ.{u} ≫ right.{u} :=
    comp_gluing (D := Scheme.{u}) (p := a) ha (glued_some.{u} n)
  exact graph_eq_diagonal.{u} (coordinateChart.{u} n) h

private lemma graph_lifts {C : Scheme.{u}} (o : X.{u} ⟶ C) (i : C ⟶ Y.{u}) [IsClosedImmersion i]
    (fac : diagonal.{u} = o ≫ i) : ∃ G : U.{u} ⟶ C, G ≫ i = graph.{u} := by
  apply closedLiftFromCoordinates (B := Dual R.{u}) (D := fun n ↦ Dual (Trunc.{u} n))
    (fun n ↦ dualMap (coord.{u} n)) (fun _ ↦ dualCoord_eq_zero.{u}) graph.{u} i
  intro n
  refine ⟨coordinateChart.{u} n ≫ left.{u} ≫ o, ?_⟩
  change (coordinateChart.{u} n ≫ left.{u} ≫ o) ≫ i = coordinateChart.{u} n ≫ graph.{u}
  simp only [Category.assoc, ← fac, coordinate_graph.{u}]

private lemma testRed_graph : (testRed.{u} ≫ test.{u}) ≫ graph.{u} = (testRed.{u} ≫ test.{u}) ≫ left.{u} ≫ diagonal.{u} := by
  apply graph_eq_diagonal.{u}
  have hred : (testRed.{u} ≫ test.{u}) ≫ left.{u} = (testRed.{u} ≫ test.{u}) ≫ σ.{u} ≫ right.{u} := by
    calc
      _ = testRed.{u} ≫ test.{u} ≫ left.{u} := Category.assoc _ _ _
      _ = testRed.{u} ≫ test.{u} ≫ right.{u} := congrArg (testRed.{u} ≫ ·) test_glued.{u}
      _ = (testRed.{u} ≫ test.{u} ≫ σ.{u}) ≫ right.{u} := by rw [testRed_fixed.{u}, Category.assoc]
      _ = _ := by simp only [Category.assoc]
  exact hred

private lemma liftOpenOfSurjective {T T₀ D C : Scheme.{u}} (s : T₀ ⟶ T)
    (hs : Function.Surjective s) (o : D ⟶ C) [IsOpenImmersion o] (g : T ⟶ C) (d : T ⟶ D)
    (he : s ≫ g = s ≫ d ≫ o) : ∃ l : T ⟶ D, l ≫ o = g := by
  have hrange : Set.range g ⊆ Set.range o := by
    rintro _ ⟨x, rfl⟩
    obtain ⟨y, rfl⟩ := hs x
    exact ⟨d (s y), (congrArg (fun f : T₀ ⟶ C ↦ f y) he).symm⟩
  exact ⟨IsOpenImmersion.lift o g hrange, IsOpenImmersion.lift_fac o g hrange⟩

private lemma test_does_not_lift (l : affine (Dual K.{u}) ⟶ X.{u})
    (hlift : test.{u} ≫ graph.{u} = l ≫ diagonal.{u}) : False := by
  have hleft : test.{u} ≫ left.{u} = l := by
    simpa only [Category.assoc, graph_fst.{u}, pullback.diagonal_fst, Category.comp_id] using
      congrArg (fun f ↦ f ≫ pullback.fst _ _) hlift
  have hright : test.{u} ≫ σ.{u} ≫ right.{u} = l := by
    simpa only [Category.assoc, graph_snd.{u}, pullback.diagonal_snd, Category.comp_id] using
      congrArg (fun f ↦ f ≫ pullback.snd _ _) hlift
  apply test_ne.{u}
  apply (cancel_mono right.{u}).mp
  rw [Category.assoc, ← test_glued.{u}, hleft, hright]

/-- The sign graph forces every closed factor to contain an infinitesimal test point.
Its reduced point lies on the diagonal, which forces an open factor to contain it too. -/
private theorem diagonal_factors_impossible {C : Scheme.{u}}
    (o : X.{u} ⟶ C) (i : C ⟶ Y.{u}) [IsOpenImmersion o] [IsClosedImmersion i]
    (fac : diagonal.{u} = o ≫ i) : False := by
  obtain ⟨G, hG⟩ := graph_lifts.{u} o i fac
  have hpoints : testRed.{u} ≫ (test.{u} ≫ G) = testRed.{u} ≫ (test.{u} ≫ left.{u}) ≫ o := by
    apply (cancel_mono i).mp
    simp only [Category.assoc, hG, ← fac]
    simpa only [Category.assoc] using testRed_graph.{u}
  obtain ⟨l, hl⟩ := liftOpenOfSurjective testRed.{u} (firstFactor_surj K.{u}) o (test.{u} ≫ G)
    (test.{u} ≫ left.{u}) hpoints
  apply test_does_not_lift.{u} l
  rw [fac, ← Category.assoc, hl, Category.assoc, hG]

end

end NonStrongDiagonal

/-- The diagonal of the glued scheme has no open-then-closed factorization. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_101602.main) := by
  intro h
  obtain ⟨C, o, i, ho, hi, fac⟩ := h NonStrongDiagonal.X
  let _ : IsOpenImmersion o := ho
  let _ : IsClosedImmersion i := hi
  exact NonStrongDiagonal.diagonal_factors_impossible o i fac
