import OMAStatements.S_mo_462047
import Mathlib.Analysis.Convex.Contractible
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

namespace Mathoverflow462047

open scoped ContDiff Manifold

abbrev Euclidean (d : ℕ) := EuclideanSpace ℝ (Fin d)

noncomputable abbrev model (d : ℕ) := 𝓘(ℝ, Euclidean d)

/-- A Lie integral identifies `G` with the derived subgroup by a smooth injective
homomorphism. This allows the derived subgroup to be an immersed Lie subgroup.
When `connected` is true, the ambient group must also be connected. -/
def AdmitsIntegral {d : ℕ} (G : Type) [Group G] [TopologicalSpace G]
    [ChartedSpace (Euclidean d) G] (connected : Bool) : Prop :=
  ∃ (e : ℕ) (H : Type) (_ : Group H) (_ : TopologicalSpace H)
    (_ : ChartedSpace (Euclidean e) H),
    T2Space H ∧ SecondCountableTopology H ∧
    LieGroup (model e) ∞ H ∧
    (connected = true → ConnectedSpace H) ∧
    ∃ f : G →* H, Function.Injective f ∧ f.range = commutator H ∧
      ContMDiff (model d) (model e) ∞ f

section Counterexample

/-! ### Part 1: The 9-dimensional simply connected polynomial Lie group `G9` -/

/-- Explicit 7-tuple of coordinates `(x₂, x₃, x₄, x₅, x₆, x₇, x₈)` of the class-2 normal subgroup
`A` in `G9 = ℝ ⋊ (ℝ ⋊ A)`. -/
private structure Vec7 where
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ

private lemma Vec7_ext {a b : Vec7} (h2 : a.c2 = b.c2) (h3 : a.c3 = b.c3) (h4 : a.c4 = b.c4)
    (h5 : a.c5 = b.c5) (h6 : a.c6 = b.c6) (h7 : a.c7 = b.c7) (h8 : a.c8 = b.c8) : a = b := by
  cases a; cases b; simp_all

private noncomputable def mulA (a b : Vec7) : Vec7 where
  c2 := a.c2 + b.c2
  c3 := a.c3 + b.c3
  c4 := a.c4 + b.c4
  c5 := a.c5 + b.c5
  c6 := a.c6 + b.c6
  c7 := a.c7 + b.c7
  c8 := a.c8 + b.c8 + (1 / 2 : ℝ) * (a.c2 * b.c5 - a.c5 * b.c2 - a.c2 * b.c3 + a.c3 * b.c2)

private noncomputable def negA (a : Vec7) : Vec7 :=
  ⟨-a.c2, -a.c3, -a.c4, -a.c5, -a.c6, -a.c7, -a.c8⟩

private noncomputable def expAd2 (u : ℝ) (a : Vec7) : Vec7 where
  c2 := a.c2
  c3 := a.c3
  c4 := a.c4
  c5 := a.c5 + u * a.c2
  c6 := a.c6
  c7 := a.c7 + u * a.c5 + (1 / 2 : ℝ) * u ^ 2 * a.c2
  c8 := a.c8 + u * a.c4

private noncomputable def expAd1 (r : ℝ) (a : Vec7) : Vec7 where
  c2 := a.c2
  c3 := a.c3 + r * a.c2
  c4 := a.c4 + r * a.c3 + (1 / 2 : ℝ) * r ^ 2 * a.c2
  c5 := a.c5
  c6 := a.c6 + r * a.c4 + (1 / 2 : ℝ) * r ^ 2 * a.c3 + (1 / 6 : ℝ) * r ^ 3 * a.c2
  c7 := a.c7 + r * a.c6 + (1 / 2 : ℝ) * r ^ 2 * a.c4 + (1 / 6 : ℝ) * r ^ 3 * a.c3 +
    (1 / 24 : ℝ) * r ^ 4 * a.c2
  c8 := a.c8 + r * a.c7 + (1 / 2 : ℝ) * r ^ 2 * a.c6 + (1 / 6 : ℝ) * r ^ 3 * a.c4 +
    (1 / 24 : ℝ) * r ^ 4 * a.c3 + (1 / 120 : ℝ) * r ^ 5 * a.c2

private noncomputable def cocycle12 (r t : ℝ) : Vec7 where
  c2 := r * t
  c3 := (1 / 2 : ℝ) * r ^ 2 * t
  c4 := (1 / 6 : ℝ) * r ^ 3 * t
  c5 := -(1 / 2 : ℝ) * r * t ^ 2
  c6 := (1 / 24 : ℝ) * r ^ 4 * t
  c7 := (1 / 6 : ℝ) * r * t ^ 3 + (1 / 120 : ℝ) * r ^ 5 * t
  c8 := (1 / 12 : ℝ) * r ^ 2 * t ^ 3 - (1 / 12 : ℝ) * r ^ 3 * t ^ 2 + (1 / 720 : ℝ) * r ^ 6 * t

/-- Carrier of our 9-dimensional simply connected Lie group, equal to `Euclidean 9`. -/
private def G9 : Type := Euclidean 9

private noncomputable instance : TopologicalSpace G9 :=
  inferInstanceAs (TopologicalSpace (Euclidean 9))

private instance : T2Space G9 :=
  inferInstanceAs (T2Space (Euclidean 9))

private instance : SecondCountableTopology G9 :=
  inferInstanceAs (SecondCountableTopology (Euclidean 9))

private noncomputable instance : ChartedSpace (Euclidean 9) G9 :=
  inferInstanceAs (ChartedSpace (Euclidean 9) (Euclidean 9))

private instance : IsManifold (model 9) ∞ G9 :=
  inferInstanceAs (IsManifold (model 9) ∞ (Euclidean 9))

private instance : SimplyConnectedSpace G9 :=
  inferInstanceAs (SimplyConnectedSpace (Euclidean 9))

/-- Coordinate read `G9 → ℝ`. -/
private def coord (x : G9) (i : Fin 9) : ℝ :=
  (show Euclidean 9 from x).ofLp i

/-- Construct an element of `G9` from a function `Fin 9 → ℝ`. -/
private def mkG9 (f : Fin 9 → ℝ) : G9 :=
  (WithLp.equiv 2 (Fin 9 → ℝ)).symm f

@[simp]
private lemma coord_mkG9 (f : Fin 9 → ℝ) (i : Fin 9) : coord (mkG9 f) i = f i := rfl

private lemma G9_ext {x y : G9} (h : ∀ i : Fin 9, coord x i = coord y i) : x = y :=
  PiLp.ext h

private def tail7 (x : G9) : Vec7 :=
  ⟨coord x 2, coord x 3, coord x 4, coord x 5, coord x 6, coord x 7, coord x 8⟩

private def ofParts (x0 x1 : ℝ) (a : Vec7) : G9 :=
  mkG9 ![x0, x1, a.c2, a.c3, a.c4, a.c5, a.c6, a.c7, a.c8]

private noncomputable def gmul (x y : G9) : G9 :=
  ofParts (coord x 0 + coord y 0) (coord x 1 + coord y 1)
    (mulA (expAd2 (-coord y 1) (mulA (cocycle12 (-coord y 0) (coord x 1))
      (expAd1 (-coord y 0) (tail7 x)))) (tail7 y))

private def gone : G9 := mkG9 0

private noncomputable def ginv (x : G9) : G9 :=
  ofParts (-coord x 0) (-coord x 1)
    (mulA (cocycle12 (coord x 0) (-coord x 1))
      (expAd1 (coord x 0) (expAd2 (coord x 1) (negA (tail7 x)))))

private lemma mulA_assoc (a b c : Vec7) : mulA (mulA a b) c = mulA a (mulA b c) := by
  apply Vec7_ext <;> dsimp [mulA] <;> ring

private lemma mulA_zero_left (a : Vec7) : mulA ⟨0, 0, 0, 0, 0, 0, 0⟩ a = a := by
  apply Vec7_ext <;> dsimp [mulA] <;> ring

private lemma mulA_zero_right (a : Vec7) : mulA a ⟨0, 0, 0, 0, 0, 0, 0⟩ = a := by
  apply Vec7_ext <;> dsimp [mulA] <;> ring

private lemma mulA_negA_left (a : Vec7) : mulA (negA a) a = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
  apply Vec7_ext <;> dsimp [mulA, negA] <;> ring

private lemma expAd2_zero (a : Vec7) : expAd2 0 a = a := by
  apply Vec7_ext <;> dsimp [expAd2] <;> ring

private lemma expAd1_zero (a : Vec7) : expAd1 0 a = a := by
  apply Vec7_ext <;> dsimp [expAd1] <;> ring

private lemma expAd2_add (u v : ℝ) (a : Vec7) : expAd2 (u + v) a = expAd2 u (expAd2 v a) := by
  apply Vec7_ext <;> dsimp [expAd2] <;> ring

private lemma expAd1_add (r s : ℝ) (a : Vec7) : expAd1 (r + s) a = expAd1 r (expAd1 s a) := by
  apply Vec7_ext <;> dsimp [expAd1] <;> ring

private lemma expAd2_mulA (u : ℝ) (a b : Vec7) :
    expAd2 u (mulA a b) = mulA (expAd2 u a) (expAd2 u b) := by
  apply Vec7_ext <;> dsimp [expAd2, mulA] <;> ring

private lemma expAd1_mulA (r : ℝ) (a b : Vec7) :
    expAd1 r (mulA a b) = mulA (expAd1 r a) (expAd1 r b) := by
  apply Vec7_ext <;> dsimp [expAd1, mulA] <;> ring

private lemma cocycle12_add (r s t : ℝ) :
    cocycle12 (r + s) t = mulA (cocycle12 r t) (expAd1 r (cocycle12 s t)) := by
  apply Vec7_ext <;> dsimp [cocycle12, mulA, expAd1] <;> ring

@[simp]
private lemma tail7_ofParts (x0 x1 : ℝ) (a : Vec7) : tail7 (ofParts x0 x1 a) = a := rfl

@[simp]
private lemma coord_ofParts_0 (x0 x1 : ℝ) (a : Vec7) : coord (ofParts x0 x1 a) 0 = x0 := rfl

@[simp]
private lemma coord_ofParts_1 (x0 x1 : ℝ) (a : Vec7) : coord (ofParts x0 x1 a) 1 = x1 := rfl

private lemma ofParts_eq_iff {x0 y0 x1 y1 : ℝ} {a b : Vec7} :
    ofParts x0 x1 a = ofParts y0 y1 b ↔ x0 = y0 ∧ x1 = y1 ∧ a = b := by
  refine ⟨fun h => ⟨congrArg (coord · 0) h, congrArg (coord · 1) h,
    by simpa using congrArg tail7 h⟩, ?_⟩
  rintro ⟨rfl, rfl, rfl⟩; rfl

private lemma ofParts_self (x : G9) : ofParts (coord x 0) (coord x 1) (tail7 x) = x := by
  apply G9_ext; intro i; fin_cases i <;> rfl

private noncomputable instance : Group G9 where
  mul := gmul
  one := gone
  inv := ginv
  mul_assoc x y z := by
    change gmul (gmul x y) z = gmul x (gmul y z)
    dsimp only [gmul]
    rw [ofParts_eq_iff]
    refine ⟨by dsimp [ofParts]; ring, by dsimp [ofParts]; ring, ?_⟩
    simp only [coord_ofParts_0, coord_ofParts_1, tail7_ofParts,
      neg_add, expAd1_mulA, expAd2_mulA, mulA_assoc]
    apply Vec7_ext <;> dsimp [mulA, expAd1, expAd2, cocycle12] <;> ring
  one_mul x := by
    change gmul gone x = x
    conv_rhs => rw [← ofParts_self x]
    dsimp only [gmul]
    rw [ofParts_eq_iff]
    refine ⟨zero_add _, zero_add _, ?_⟩
    have hc : cocycle12 (-coord x 0) 0 = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
      apply Vec7_ext <;> dsimp [cocycle12] <;> ring
    have he1 : expAd1 (-coord x 0) (tail7 gone) = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
      apply Vec7_ext <;> dsimp [expAd1, tail7, gone] <;> ring
    have he2 : expAd2 (-coord x 1) ⟨0, 0, 0, 0, 0, 0, 0⟩ = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
      apply Vec7_ext <;> dsimp [expAd2] <;> ring
    change mulA (expAd2 (-coord x 1) (mulA (cocycle12 (-coord x 0) 0)
      (expAd1 (-coord x 0) (tail7 gone)))) (tail7 x) = tail7 x
    rw [hc, he1, mulA_zero_left, he2, mulA_zero_left]
  mul_one x := by
    change gmul x gone = x
    conv_rhs => rw [← ofParts_self x]
    dsimp only [gmul]
    rw [ofParts_eq_iff]
    refine ⟨add_zero _, add_zero _, ?_⟩
    have hc : cocycle12 (-0) (coord x 1) = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
      apply Vec7_ext <;> dsimp [cocycle12] <;> ring
    change mulA (expAd2 (-0) (mulA (cocycle12 (-0) (coord x 1))
      (expAd1 (-0) (tail7 x)))) ⟨0, 0, 0, 0, 0, 0, 0⟩ = tail7 x
    rw [hc, mulA_zero_left, neg_zero, expAd1_zero, expAd2_zero, mulA_zero_right]
  inv_mul_cancel x := by
    change gmul (ginv x) x = gone
    conv_rhs => rw [← ofParts_self gone]
    dsimp only [gmul, ginv]
    rw [ofParts_eq_iff]
    refine ⟨neg_add_cancel _, neg_add_cancel _, ?_⟩
    simp only [coord_ofParts_1, tail7_ofParts,
      expAd1_mulA, ← expAd1_add, neg_add_cancel, expAd1_zero, ← mulA_assoc]
    have hc : mulA (cocycle12 (-coord x 0) (-coord x 1))
        (expAd1 (-coord x 0) (cocycle12 (coord x 0) (-coord x 1))) = ⟨0, 0, 0, 0, 0, 0, 0⟩ := by
      rw [← cocycle12_add, neg_add_cancel]; apply Vec7_ext <;> dsimp [cocycle12] <;> ring
    rw [hc, mulA_zero_left, ← expAd2_add, neg_add_cancel, expAd2_zero, mulA_negA_left]
    rfl

private noncomputable instance : Bracket G9 G9 := commutatorElement

private lemma contDiff_coord (i : Fin 9) :
    ContDiff ℝ ∞ (fun x : Euclidean 9 => coord x i) :=
  (EuclideanSpace.proj i : Euclidean 9 →L[ℝ] ℝ).contDiff

private lemma contDiff_mkG9_of_coords {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (F : E → Fin 9 → ℝ) (hF : ∀ i : Fin 9, ContDiff ℝ ∞ (fun p => F p i)) :
    ContDiff ℝ ∞ (fun p : E => (show Euclidean 9 from mkG9 (F p))) :=
  (EuclideanSpace.equiv (Fin 9) ℝ).symm.contDiff.comp (contDiff_pi.mpr hF)

private lemma contDiff_gmul :
    ContDiff ℝ ∞ (fun p : Euclidean 9 × Euclidean 9 => (show Euclidean 9 from gmul p.1 p.2)) := by
  refine contDiff_mkG9_of_coords
    (fun p : Euclidean 9 × Euclidean 9 => fun i => coord (gmul p.1 p.2) i) fun i => ?_
  have hc : ∀ j, ContDiff ℝ ∞ (fun p : Euclidean 9 × Euclidean 9 => coord p.1 j) :=
    fun j => (contDiff_coord j).comp contDiff_fst
  have hd : ∀ j, ContDiff ℝ ∞ (fun p : Euclidean 9 × Euclidean 9 => coord p.2 j) :=
    fun j => (contDiff_coord j).comp contDiff_snd
  fin_cases i <;>
    (dsimp [gmul, ofParts, tail7, mulA, expAd1, expAd2, cocycle12]; fun_prop)

private lemma contDiff_ginv :
    ContDiff ℝ ∞ (fun x : Euclidean 9 => (show Euclidean 9 from ginv x)) := by
  refine contDiff_mkG9_of_coords
    (fun x : Euclidean 9 => fun i => coord (ginv x) i) fun i => ?_
  have hc : ∀ j, ContDiff ℝ ∞ (fun x : Euclidean 9 => coord x j) := contDiff_coord
  fin_cases i <;>
    (dsimp [ginv, ofParts, tail7, mulA, negA, expAd1, expAd2, cocycle12]; fun_prop)

private instance : LieGroup (model 9) ∞ G9 where
  contMDiff_mul := by
    have h := contDiff_gmul.contMDiff
    exact h.comp (contMDiff_fst.prodMk_space contMDiff_snd)
  contMDiff_inv := contDiff_ginv.contMDiff

private instance : IsTopologicalGroup G9 where
  continuous_mul := contDiff_gmul.continuous
  continuous_inv := contDiff_ginv.continuous

/-- The nine 1-parameter coordinate subgroups `oneP i : ℝ → G9`. -/
private def oneP (i : Fin 9) (t : ℝ) : G9 :=
  mkG9 (fun j => if j = i then t else 0)

private lemma continuous_oneP (i : Fin 9) : Continuous (oneP i) := by
  change Continuous (fun t : ℝ => (show Euclidean 9 from mkG9 (fun j => if j = i then t else 0)))
  refine (contDiff_mkG9_of_coords _ fun j => ?_).continuous
  by_cases h : j = i
  · simp only [h, ↓reduceIte]; exact contDiff_id
  · simp only [h, ↓reduceIte]; exact contDiff_const

private lemma oneP_zero (i : Fin 9) : oneP i 0 = 1 := by
  apply G9_ext; intro j
  change (if j = i then (0 : ℝ) else 0) = 0
  split_ifs <;> rfl

private lemma oneP_add (i : Fin 9) (s t : ℝ) : oneP i (s + t) = oneP i s * oneP i t := by
  apply G9_ext; intro j
  change coord (oneP i (s + t)) j = coord (gmul (oneP i s) (oneP i t)) j
  fin_cases i <;> fin_cases j <;>
    dsimp [oneP, gmul, ofParts, tail7, mulA, expAd1, expAd2, cocycle12] <;> ring

private lemma oneP_inv (i : Fin 9) (t : ℝ) : (oneP i t)⁻¹ = oneP i (-t) :=
  inv_eq_of_mul_eq_one_left (by rw [← oneP_add, neg_add_cancel, oneP_zero])

/-- Exact Malcev factorization of every element of `G9` into the nine 1-parameter subgroups. -/
private lemma G9_factor (x : G9) :
    x = oneP 0 (coord x 0) * oneP 1 (coord x 1) * oneP 2 (coord x 2) * oneP 3 (coord x 3) *
      oneP 4 (coord x 4) * oneP 5 (coord x 5) * oneP 6 (coord x 6) * oneP 7 (coord x 7) *
      oneP 8 (coord x 8 + (1 / 2 : ℝ) * (coord x 2 * coord x 3 - coord x 2 * coord x 5)) := by
  set r := coord x 8 + (1 / 2 : ℝ) * (coord x 2 * coord x 3 - coord x 2 * coord x 5)
  apply G9_ext; intro j
  change coord x j = coord (gmul (gmul (gmul (gmul (gmul (gmul (gmul (gmul
    (oneP 0 (coord x 0)) (oneP 1 (coord x 1))) (oneP 2 (coord x 2))) (oneP 3 (coord x 3)))
    (oneP 4 (coord x 4))) (oneP 5 (coord x 5))) (oneP 6 (coord x 6))) (oneP 7 (coord x 7)))
    (oneP 8 r)) j
  fin_cases j <;>
    dsimp [gmul, oneP, ofParts, tail7, mulA, expAd1, expAd2, cocycle12, r] <;> ring

/-! ### Part 2: Disconnected 2-component Lie integral `H9 = G9 ⋊_σ (ℤ/2ℤ)` -/

/-- Sign vector `(-1, -1, +1, -1, +1, -1, -1, +1, -1)` of the `ℤ/2ℤ`-grading on `𝔤`. -/
private def sigmaSign : Fin 9 → ℝ := ![-1, -1, 1, -1, 1, -1, -1, 1, -1]

private noncomputable def sigmaFun (x : G9) : G9 :=
  mkG9 (fun i => sigmaSign i * coord x i)

private lemma sigmaFun_invol (x : G9) : sigmaFun (sigmaFun x) = x := by
  apply G9_ext; intro i
  fin_cases i <;> simp [sigmaFun, sigmaSign]

private lemma sigmaFun_one : sigmaFun 1 = 1 := by
  apply G9_ext; intro i
  change coord (sigmaFun gone) i = coord gone i
  fin_cases i <;> simp [sigmaFun, sigmaSign, gone]

private lemma sigmaFun_mul (x y : G9) : sigmaFun (x * y) = sigmaFun x * sigmaFun y := by
  apply G9_ext; intro i
  change coord (sigmaFun (gmul x y)) i = coord (gmul (sigmaFun x) (sigmaFun y)) i
  fin_cases i <;>
    dsimp [sigmaFun, sigmaSign, gmul, ofParts, tail7, mulA, expAd1, expAd2, cocycle12] <;>
    ring

private lemma contDiff_sigmaFun :
    ContDiff ℝ ∞ (fun x : Euclidean 9 => (show Euclidean 9 from sigmaFun x)) :=
  contDiff_mkG9_of_coords _ fun i => contDiff_const.mul (contDiff_coord i)

/-- The 2-component 9-dimensional Lie group `H9 = G9 ⋊_σ (ℤ/2ℤ)`, modeled on `G9 ⊕ G9` where
`Sum.inl x` is `(x, 0)` and `Sum.inr x` is `(x, 1)`. -/
private abbrev H9 : Type := G9 ⊕ G9

private noncomputable def hmul : H9 → H9 → H9
  | Sum.inl x, Sum.inl y => Sum.inl (x * y)
  | Sum.inl x, Sum.inr y => Sum.inr (x * y)
  | Sum.inr x, Sum.inl y => Sum.inr (x * sigmaFun y)
  | Sum.inr x, Sum.inr y => Sum.inl (x * sigmaFun y)

private noncomputable def hinv : H9 → H9
  | Sum.inl x => Sum.inl x⁻¹
  | Sum.inr x => Sum.inr (sigmaFun x⁻¹)

private noncomputable instance instGroupH9 : Group H9 where
  mul := hmul
  one := Sum.inl 1
  inv := hinv
  mul_assoc a b c := by
    change hmul (hmul a b) c = hmul a (hmul b c)
    rcases a with x | x <;> rcases b with y | y <;> rcases c with z | z <;>
      simp [hmul, mul_assoc, sigmaFun_mul, sigmaFun_invol]
  one_mul a := by
    change hmul (Sum.inl 1) a = a
    rcases a with x | x <;> simp [hmul]
  mul_one a := by
    change hmul a (Sum.inl 1) = a
    rcases a with x | x <;> simp [hmul, sigmaFun_one]
  inv_mul_cancel a := by
    rcases a with x | x
    · change Sum.inl (x⁻¹ * x) = Sum.inl 1; simp
    · change Sum.inl (sigmaFun x⁻¹ * sigmaFun x) = Sum.inl 1
      rw [← sigmaFun_mul, inv_mul_cancel, sigmaFun_one]

private lemma lieGroup_H9 : LieGroup (model 9) ∞ H9 where
  contMDiff_mul := by
    intro p
    have hun : ContMDiff (model 9) (model 9) ∞ (Sum.elim (id : G9 → G9) id) :=
      contMDiff_id.sumElim contMDiff_id
    have hsigma : ContMDiff (model 9) (model 9) ∞ sigmaFun := contDiff_sigmaFun.contMDiff
    have hmulG : ContMDiff ((model 9).prod (model 9)) (model 9) ∞
        (fun q : G9 × G9 => q.1 * q.2) := contMDiff_mul (model 9) ∞
    have hu1 : ContMDiff ((model 9).prod (model 9)) (model 9) ∞
        (fun q : H9 × H9 => Sum.elim id id q.1) := hun.comp contMDiff_fst
    have hu2 : ContMDiff ((model 9).prod (model 9)) (model 9) ∞
        (fun q : H9 × H9 => Sum.elim id id q.2) := hun.comp contMDiff_snd
    have hoL : IsOpen (Set.range (Sum.inl : G9 → H9)) := isOpen_range_inl
    have hoR : IsOpen (Set.range (Sum.inr : G9 → H9)) := isOpen_range_inr
    rcases p with ⟨x | x, y | y⟩
    · exact ((ContMDiff.inl.comp (hmulG.comp (hu1.prodMk hu2))).contMDiffAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hoL.prod hoL).mem_nhds ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩)
          (by rintro ⟨_, _⟩ ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩; rfl))
    · exact ((ContMDiff.inr.comp (hmulG.comp (hu1.prodMk hu2))).contMDiffAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hoL.prod hoR).mem_nhds ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩)
          (by rintro ⟨_, _⟩ ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩; rfl))
    · exact ((ContMDiff.inr.comp
          (hmulG.comp (hu1.prodMk (hsigma.comp hu2)))).contMDiffAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hoR.prod hoL).mem_nhds ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩)
          (by rintro ⟨_, _⟩ ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩; rfl))
    · exact ((ContMDiff.inl.comp
          (hmulG.comp (hu1.prodMk (hsigma.comp hu2)))).contMDiffAt).congr_of_eventuallyEq
        (Filter.eventually_of_mem ((hoR.prod hoR).mem_nhds ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩)
          (by rintro ⟨_, _⟩ ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩; rfl))
  contMDiff_inv := by
    have hsigma : ContMDiff (model 9) (model 9) ∞ sigmaFun := contDiff_sigmaFun.contMDiff
    have hinvG : ContMDiff (model 9) (model 9) ∞ (fun x : G9 => x⁻¹) := contDiff_ginv.contMDiff
    have hres : ContMDiff (model 9) (model 9) ∞
        (Sum.elim ((Sum.inl : G9 → H9) ∘ fun x : G9 => x⁻¹)
          ((Sum.inr : G9 → H9) ∘ sigmaFun ∘ fun x : G9 => x⁻¹)) :=
      (ContMDiff.inl.comp hinvG).sumElim (ContMDiff.inr.comp (hsigma.comp hinvG))
    have heq : (fun a : H9 => a⁻¹) = Sum.elim ((Sum.inl : G9 → H9) ∘ fun x : G9 => x⁻¹)
        ((Sum.inr : G9 → H9) ∘ sigmaFun ∘ fun x : G9 => x⁻¹) := by
      funext a; rcases a with x | x <;> rfl
    rwa [heq]

private noncomputable def inclH : G9 →* H9 where
  toFun := Sum.inl
  map_one' := rfl
  map_mul' _ _ := rfl

private lemma odd_oneP_mem_commH {i : Fin 9} (hi : sigmaSign i = -1) (t : ℝ) :
    inclH (oneP i t) ∈ commutator H9 := by
  have hsig : sigmaFun (oneP i (t / 2)) = oneP i (-t / 2) := by
    apply G9_ext; intro j
    by_cases h : j = i
    · subst h; simp only [sigmaFun, oneP, coord_mkG9, ↓reduceIte, hi]; ring
    · simp [sigmaFun, oneP, h]
  have hsig' : sigmaFun (oneP i (-t / 2)) = oneP i (t / 2) := by
    rw [← hsig, sigmaFun_invol]
  let h1 : H9 := Sum.inr 1
  let h2 : H9 := Sum.inl (oneP i (-t / 2))
  have hcomm : h1 * h2 * h1⁻¹ * h2⁻¹ = Sum.inl (oneP i t) := by
    change hmul (hmul (hmul (Sum.inr 1) (Sum.inl (oneP i (-t / 2)))) (hinv (Sum.inr 1)))
      (hinv (Sum.inl (oneP i (-t / 2)))) = Sum.inl (oneP i t)
    simp only [hmul, hinv, inv_one, sigmaFun_one, one_mul, mul_one, hsig', oneP_inv,
      show -(-t / 2) = t / 2 by ring, ← oneP_add, show t / 2 + t / 2 = t by ring]
  have hmem : h1 * h2 * h1⁻¹ * h2⁻¹ ∈ commutator H9 := by
    rw [← commutatorElement_def]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top h1) (Subgroup.mem_top h2)
  change Sum.inl (oneP i t) ∈ commutator H9
  rwa [← hcomm]

private lemma all_oneP_mem_commH (i : Fin 9) (t : ℝ) : inclH (oneP i t) ∈ commutator H9 := by
  have h0 : ∀ s, inclH (oneP 0 s) ∈ commutator H9 := odd_oneP_mem_commH rfl
  have h1 : ∀ s, inclH (oneP 1 s) ∈ commutator H9 := odd_oneP_mem_commH rfl
  have h3 : ∀ s, inclH (oneP 3 s) ∈ commutator H9 := odd_oneP_mem_commH rfl
  have h5 : ∀ s, inclH (oneP 5 s) ∈ commutator H9 := odd_oneP_mem_commH rfl
  have h6 : ∀ s, inclH (oneP 6 s) ∈ commutator H9 := odd_oneP_mem_commH rfl
  have h8 : ∀ s, inclH (oneP 8 s) ∈ commutator H9 := odd_oneP_mem_commH rfl
  have hcomm_mem : ∀ a b : G9, inclH ⁅a, b⁆ ∈ commutator H9 := fun a b => by
    rw [map_commutatorElement]
    exact Subgroup.commutator_mem_commutator (Subgroup.mem_top _) (Subgroup.mem_top _)
  have h7 : ∀ s, inclH (oneP 7 s) ∈ commutator H9 := fun s => by
    have hid : ⁅oneP 1 s, oneP 5 1⁆ = oneP 7 s := by
      rw [commutatorElement_def, oneP_inv, oneP_inv]
      apply G9_ext; intro j
      change coord (gmul (gmul (gmul (oneP 1 s) (oneP 5 1)) (oneP 1 (-s))) (oneP 5 (-1))) j =
        coord (oneP 7 s) j
      fin_cases j <;>
        dsimp [gmul, oneP, ofParts, tail7, mulA, expAd1, expAd2, cocycle12] <;> ring
    rw [← hid]; exact hcomm_mem _ _
  have h4 : ∀ s, inclH (oneP 4 s) ∈ commutator H9 := fun s => by
    let c := ⁅oneP 0 1, oneP 3 s⁆
    have hce : c = gmul (gmul (gmul (oneP 0 1) (oneP 3 s)) (oneP 0 (-1))) (oneP 3 (-s)) := by
      simp only [c, commutatorElement_def, oneP_inv]; rfl
    have hfac := G9_factor c
    have hc : coord c 0 = 0 ∧ coord c 1 = 0 ∧ coord c 2 = 0 ∧ coord c 3 = 0 ∧
        coord c 4 = s ∧ coord c 5 = 0 := by
      rw [hce]
      dsimp [gmul, oneP, ofParts, tail7, mulA, expAd1, expAd2, cocycle12]
      exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩
    rcases hc with ⟨hc0, hc1, hc2, hc3, hc4, hc5⟩
    rw [hc0, hc1, hc2, hc3, hc4, hc5, oneP_zero, oneP_zero, oneP_zero, oneP_zero, oneP_zero]
      at hfac
    simp only [one_mul, mul_one] at hfac
    set r8 := coord c 8 + (1 / 2 : ℝ) * (0 * 0 - 0 * 0)
    have hiso : oneP 4 s = c * (oneP 8 r8)⁻¹ * (oneP 7 (coord c 7))⁻¹ * (oneP 6 (coord c 6))⁻¹ := by
      generalize coord c 6 = c6, coord c 7 = c7 at hfac ⊢
      rw [hfac]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    rw [hiso, map_mul, map_mul, map_mul, map_inv, map_inv, map_inv]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hcomm_mem _ _)
      (Subgroup.inv_mem _ (h8 _))) (Subgroup.inv_mem _ (h7 _))) (Subgroup.inv_mem _ (h6 _))
  have h2 : ∀ s, inclH (oneP 2 s) ∈ commutator H9 := fun s => by
    let c := ⁅oneP 0 1, oneP 1 s⁆
    have hce : c = gmul (gmul (gmul (oneP 0 1) (oneP 1 s)) (oneP 0 (-1))) (oneP 1 (-s)) := by
      simp only [c, commutatorElement_def, oneP_inv]; rfl
    have hfac := G9_factor c
    have hc : coord c 0 = 0 ∧ coord c 1 = 0 ∧ coord c 2 = s := by
      rw [hce]
      dsimp [gmul, oneP, ofParts, tail7, mulA, expAd1, expAd2, cocycle12]
      exact ⟨by ring, by ring, by ring⟩
    rcases hc with ⟨hc0, hc1, hc2⟩
    rw [hc0, hc1, hc2, oneP_zero, oneP_zero] at hfac
    simp only [one_mul] at hfac
    set r8 := coord c 8 + (1 / 2 : ℝ) * (s * coord c 3 - s * coord c 5)
    have hiso : oneP 2 s = c * (oneP 8 r8)⁻¹ * (oneP 7 (coord c 7))⁻¹ *
        (oneP 6 (coord c 6))⁻¹ * (oneP 5 (coord c 5))⁻¹ * (oneP 4 (coord c 4))⁻¹ *
        (oneP 3 (coord c 3))⁻¹ := by
      generalize coord c 3 = c3, coord c 4 = c4, coord c 5 = c5, coord c 6 = c6,
        coord c 7 = c7 at hfac ⊢
      rw [hfac]
      simp only [mul_assoc, mul_inv_cancel, mul_one]
    rw [hiso]
    simp only [map_mul, map_inv]
    refine Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ (hcomm_mem _ _)
        (Subgroup.inv_mem _ (h8 _))) (Subgroup.inv_mem _ (h7 _)))
        (Subgroup.inv_mem _ (h6 _))) (Subgroup.inv_mem _ (h5 _)))
        (Subgroup.inv_mem _ (h4 _))) (Subgroup.inv_mem _ (h3 _))
  fin_cases i
  · exact h0 t
  · exact h1 t
  · exact h2 t
  · exact h3 t
  · exact h4 t
  · exact h5 t
  · exact h6 t
  · exact h7 t
  · exact h8 t

private lemma inclH_range_eq_commutator : inclH.range = commutator H9 := by
  apply le_antisymm
  · rintro _ ⟨x, rfl⟩
    rw [G9_factor x]
    simp only [map_mul]
    exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
      (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
        (all_oneP_mem_commH 0 _) (all_oneP_mem_commH 1 _)) (all_oneP_mem_commH 2 _))
        (all_oneP_mem_commH 3 _)) (all_oneP_mem_commH 4 _)) (all_oneP_mem_commH 5 _))
        (all_oneP_mem_commH 6 _)) (all_oneP_mem_commH 7 _)) (all_oneP_mem_commH 8 _)
  · rw [commutator_eq_closure]
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨a, b, rfl⟩
    rcases a with x | x <;> rcases b with y | y <;>
      exact ⟨_, rfl⟩

/-- `G9` admits a (2-component, 9-dimensional) Lie integral. -/
private lemma admitsIntegral_G9_false : AdmitsIntegral (d := 9) G9 false :=
  ⟨9, H9, instGroupH9, inferInstance, inferInstance, inferInstance, inferInstance, lieGroup_H9,
    fun h => Bool.noConfusion h, inclH, Sum.inl_injective, inclH_range_eq_commutator,
    ContMDiff.inl⟩

/-! ### Part 3: Characteristic filtration and rigidity of continuous automorphisms of `G9` -/

private def inF1 (x : G9) : Prop := coord x 0 = 0
private def inF2 (x : G9) : Prop := coord x 0 = 0 ∧ coord x 1 = 0
private def inF3 (x : G9) : Prop := inF2 x ∧ coord x 2 = 0
private def inF4p (x : G9) : Prop := inF3 x ∧ coord x 3 = 0 ∧ coord x 5 = 0
private def inF6 (x : G9) : Prop := inF4p x ∧ coord x 4 = 0
private def inF7 (x : G9) : Prop := inF6 x ∧ coord x 6 = 0
private def inF8 (x : G9) : Prop := inF7 x ∧ coord x 7 = 0

private lemma mul_coord0 (x y : G9) : coord (x * y) 0 = coord x 0 + coord y 0 := rfl
private lemma mul_coord1 (x y : G9) : coord (x * y) 1 = coord x 1 + coord y 1 := rfl
private lemma inv_coord0 (x : G9) : coord x⁻¹ 0 = -coord x 0 := rfl
private lemma inv_coord1 (x : G9) : coord x⁻¹ 1 = -coord x 1 := rfl

private lemma mul_coord2_of_F1 {x y : G9} (hy : inF1 y) :
    coord (x * y) 2 = coord x 2 + coord y 2 := by
  change coord (gmul x y) 2 = _
  dsimp [gmul, ofParts, tail7, mulA, expAd1, expAd2, cocycle12]
  rw [show coord y 0 = 0 from hy]
  ring

private lemma inv_coord2_of_F1 {x : G9} (hx : inF1 x) : coord x⁻¹ 2 = -coord x 2 := by
  have h := mul_coord2_of_F1 (x := x⁻¹) (y := x) hx
  rw [inv_mul_cancel] at h
  change (0 : ℝ) = coord x⁻¹ 2 + coord x 2 at h
  linarith

private lemma F2_mul {x y : G9} (hx : inF2 x) (hy : inF2 y) : inF2 (x * y) :=
  ⟨by rw [mul_coord0, hx.1, hy.1, add_zero], by rw [mul_coord1, hx.2, hy.2, add_zero]⟩

private lemma F2_inv {x : G9} (hx : inF2 x) : inF2 x⁻¹ :=
  ⟨by rw [inv_coord0, hx.1, neg_zero], by rw [inv_coord1, hx.2, neg_zero]⟩

private lemma F3_mul {x y : G9} (hx : inF3 x) (hy : inF3 y) : inF3 (x * y) :=
  ⟨F2_mul hx.1 hy.1, by rw [mul_coord2_of_F1 hy.1.1, hx.2, hy.2, add_zero]⟩

private lemma F3_inv {x : G9} (hx : inF3 x) : inF3 x⁻¹ :=
  ⟨F2_inv hx.1, by rw [inv_coord2_of_F1 hx.1.1, hx.2, neg_zero]⟩

private lemma mul_F3_coords {x y : G9} (hx : inF3 x) (hy : inF3 y) :
    coord (x * y) 3 = coord x 3 + coord y 3 ∧
    coord (x * y) 4 = coord x 4 + coord y 4 ∧
    coord (x * y) 5 = coord x 5 + coord y 5 ∧
    coord (x * y) 6 = coord x 6 + coord y 6 ∧
    coord (x * y) 7 = coord x 7 + coord y 7 ∧
    coord (x * y) 8 = coord x 8 + coord y 8 := by
  rcases hx with ⟨⟨_, hx1⟩, hx2⟩
  rcases hy with ⟨⟨hy0, hy1⟩, hy2⟩
  change coord (gmul x y) 3 = _ ∧ coord (gmul x y) 4 = _ ∧ coord (gmul x y) 5 = _ ∧
    coord (gmul x y) 6 = _ ∧ coord (gmul x y) 7 = _ ∧ coord (gmul x y) 8 = _
  dsimp [gmul, ofParts, tail7, mulA, expAd1, expAd2, cocycle12]
  simp only [hx1, hx2, hy0, hy1, hy2]
  exact ⟨by ring, by ring, by ring, by ring, by ring, by ring⟩

private lemma inv_F3_coords {x : G9} (hx : inF3 x) :
    coord x⁻¹ 3 = -coord x 3 ∧ coord x⁻¹ 4 = -coord x 4 ∧ coord x⁻¹ 5 = -coord x 5 ∧
    coord x⁻¹ 6 = -coord x 6 ∧ coord x⁻¹ 7 = -coord x 7 ∧ coord x⁻¹ 8 = -coord x 8 := by
  have hm := mul_F3_coords (F3_inv hx) hx
  rw [inv_mul_cancel] at hm
  have h1 : ∀ i : Fin 9, coord 1 i = 0 := fun _ => rfl
  simp only [h1] at hm
  exact ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- Reusable helper turning a coordinate-vanishing predicate into a subgroup of `G9`. -/
private noncomputable def subF2 : Subgroup G9 where
  carrier := {x | inF2 x}
  one_mem' := ⟨rfl, rfl⟩
  mul_mem' := F2_mul
  inv_mem' := F2_inv

private noncomputable def subF3 : Subgroup G9 where
  carrier := {x | inF3 x}
  one_mem' := ⟨⟨rfl, rfl⟩, rfl⟩
  mul_mem' := F3_mul
  inv_mem' := F3_inv

private noncomputable def subF4p : Subgroup G9 where
  carrier := {x | inF4p x}
  one_mem' := ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩
  mul_mem' {x y} hx hy := by
    have hm := mul_F3_coords hx.1 hy.1
    exact ⟨F3_mul hx.1 hy.1, by linarith [hx.2.1, hy.2.1], by linarith [hx.2.2, hy.2.2]⟩
  inv_mem' {x} hx := by
    have hi := inv_F3_coords hx.1
    exact ⟨F3_inv hx.1, by linarith [hx.2.1], by linarith [hx.2.2]⟩

private noncomputable def subF6 : Subgroup G9 where
  carrier := {x | inF6 x}
  one_mem' := ⟨subF4p.one_mem, rfl⟩
  mul_mem' {x y} hx hy := by
    have hm := mul_F3_coords hx.1.1 hy.1.1
    exact ⟨subF4p.mul_mem hx.1 hy.1, by linarith [hx.2, hy.2]⟩
  inv_mem' {x} hx := by
    have hi := inv_F3_coords hx.1.1
    exact ⟨subF4p.inv_mem hx.1, by linarith [hx.2]⟩

private noncomputable def subF7 : Subgroup G9 where
  carrier := {x | inF7 x}
  one_mem' := ⟨subF6.one_mem, rfl⟩
  mul_mem' {x y} hx hy := by
    have hm := mul_F3_coords hx.1.1.1 hy.1.1.1
    exact ⟨subF6.mul_mem hx.1 hy.1, by linarith [hx.2, hy.2]⟩
  inv_mem' {x} hx := by
    have hi := inv_F3_coords hx.1.1.1
    exact ⟨subF6.inv_mem hx.1, by linarith [hx.2]⟩

private noncomputable def subF8 : Subgroup G9 where
  carrier := {x | inF8 x}
  one_mem' := ⟨subF7.one_mem, rfl⟩
  mul_mem' {x y} hx hy := by
    have hm := mul_F3_coords hx.1.1.1.1 hy.1.1.1.1
    exact ⟨subF7.mul_mem hx.1 hy.1, by linarith [hx.2, hy.2]⟩
  inv_mem' {x} hx := by
    have hi := inv_F3_coords hx.1.1.1.1
    exact ⟨subF7.inv_mem hx.1, by linarith [hx.2]⟩

/-- Exact commutator formulas for the lower central series and pairing relations. -/
private lemma comm_F0_F0 (x y : G9) :
    inF2 ⁅x, y⁆ ∧ coord ⁅x, y⁆ 2 = coord x 0 * coord y 1 - coord x 1 * coord y 0 := by
  rw [commutatorElement_def]
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp only [mul_coord0, inv_coord0]; ring
  · simp only [mul_coord1, inv_coord1]; ring
  · change coord (gmul (gmul (gmul x y) (ginv x)) (ginv y)) 2 = _
    simp only [gmul, ginv, ofParts, tail7, mulA, negA, expAd1, expAd2, cocycle12, coord_mkG9,
      Matrix.cons_val]
    ring

private lemma comm_F0_F2 (x : G9) {y : G9} (hy : inF2 y) :
    inF3 ⁅x, y⁆ ∧ coord ⁅x, y⁆ 3 = coord x 0 * coord y 2 ∧
      coord ⁅x, y⁆ 5 = coord x 1 * coord y 2 := by
  rcases hy with ⟨hy0, hy1⟩
  have hf2 := (comm_F0_F0 x y).1
  have hc2 : coord ⁅x, y⁆ 2 = 0 := by rw [(comm_F0_F0 x y).2, hy0, hy1]; ring
  refine ⟨⟨hf2, hc2⟩, ?_, ?_⟩ <;>
  · rw [commutatorElement_def]
    change coord (gmul (gmul (gmul x y) (ginv x)) (ginv y)) _ = _
    simp only [gmul, ginv, ofParts, tail7, mulA, negA, expAd1, expAd2, cocycle12, coord_mkG9,
      hy0, hy1, Matrix.cons_val]
    ring

private lemma comm_F0_F3 (x : G9) {y : G9} (hy : inF3 y) :
    inF4p ⁅x, y⁆ ∧ coord ⁅x, y⁆ 4 = coord x 0 * coord y 3 := by
  rcases hy with ⟨⟨hy0, hy1⟩, hy2⟩
  obtain ⟨hf3, hc3, hc5⟩ := comm_F0_F2 x ⟨hy0, hy1⟩
  rw [hy2, mul_zero] at hc3 hc5
  refine ⟨⟨hf3, hc3, hc5⟩, ?_⟩
  rw [commutatorElement_def]
  change coord (gmul (gmul (gmul x y) (ginv x)) (ginv y)) 4 = _
  simp only [gmul, ginv, ofParts, tail7, mulA, negA, expAd1, expAd2, cocycle12, coord_mkG9,
    hy0, hy1, hy2, Matrix.cons_val]
  ring

private lemma comm_F0_F4p (x : G9) {y : G9} (hy : inF4p y) :
    inF6 ⁅x, y⁆ ∧ coord ⁅x, y⁆ 6 = coord x 0 * coord y 4 := by
  rcases hy with ⟨hf3, hy3, hy5⟩
  obtain ⟨hf4p, hc4⟩ := comm_F0_F3 x hf3
  rw [hy3, mul_zero] at hc4
  refine ⟨⟨hf4p, hc4⟩, ?_⟩
  rcases hf3 with ⟨⟨hy0, hy1⟩, hy2⟩
  rw [commutatorElement_def]
  change coord (gmul (gmul (gmul x y) (ginv x)) (ginv y)) 6 = _
  simp only [gmul, ginv, ofParts, tail7, mulA, negA, expAd1, expAd2, cocycle12, coord_mkG9,
    hy0, hy1, hy2, hy3, hy5, Matrix.cons_val]
  ring

private lemma comm_F0_F6 (x : G9) {y : G9} (hy : inF6 y) :
    inF7 ⁅x, y⁆ ∧ coord ⁅x, y⁆ 7 = coord x 0 * coord y 6 := by
  rcases hy with ⟨hf4p, hy4⟩
  obtain ⟨hf6, hc6⟩ := comm_F0_F4p x hf4p
  rw [hy4, mul_zero] at hc6
  refine ⟨⟨hf6, hc6⟩, ?_⟩
  rcases hf4p with ⟨⟨⟨hy0, hy1⟩, hy2⟩, hy3, hy5⟩
  rw [commutatorElement_def]
  change coord (gmul (gmul (gmul x y) (ginv x)) (ginv y)) 7 = _
  simp only [gmul, ginv, ofParts, tail7, mulA, negA, expAd1, expAd2, cocycle12, coord_mkG9,
    hy0, hy1, hy2, hy3, hy4, hy5, Matrix.cons_val]
  ring

private lemma comm_F0_F7 (x : G9) {y : G9} (hy : inF7 y) :
    inF8 ⁅x, y⁆ ∧ coord ⁅x, y⁆ 8 = coord x 0 * coord y 7 := by
  rcases hy with ⟨hf6, hy6⟩
  obtain ⟨hf7, hc7⟩ := comm_F0_F6 x hf6
  rw [hy6, mul_zero] at hc7
  refine ⟨⟨hf7, hc7⟩, ?_⟩
  rcases hf6 with ⟨⟨⟨⟨hy0, hy1⟩, hy2⟩, hy3, hy5⟩, hy4⟩
  rw [commutatorElement_def]
  change coord (gmul (gmul (gmul x y) (ginv x)) (ginv y)) 8 = _
  simp only [gmul, ginv, ofParts, tail7, mulA, negA, expAd1, expAd2, cocycle12, coord_mkG9,
    hy0, hy1, hy2, hy3, hy4, hy5, hy6, Matrix.cons_val]
  ring

private lemma comm_F1_F3 {x y : G9} (hx : inF1 x) (hy : inF3 y) :
    inF7 ⁅x, y⁆ ∧ coord ⁅x, y⁆ 7 = coord x 1 * coord y 5 := by
  have hx0 : coord x 0 = 0 := hx
  obtain ⟨hf4p, hc4⟩ := comm_F0_F3 x hy
  rw [hx0, zero_mul] at hc4
  rcases hy with ⟨⟨hy0, hy1⟩, hy2⟩
  have hc6 : coord ⁅x, y⁆ 6 = 0 := by
    rw [commutatorElement_def]
    change coord (gmul (gmul (gmul x y) (ginv x)) (ginv y)) 6 = 0
    dsimp [gmul, ginv, ofParts, tail7, mulA, negA, expAd1, expAd2, cocycle12]
    rw [hx0, hy0, hy1, hy2]
    ring
  refine ⟨⟨⟨hf4p, hc4⟩, hc6⟩, ?_⟩
  rw [commutatorElement_def]
  change coord (gmul (gmul (gmul x y) (ginv x)) (ginv y)) 7 = _
  dsimp [gmul, ginv, ofParts, tail7, mulA, negA, expAd1, expAd2, cocycle12]
  rw [hx0, hy0, hy1, hy2]
  ring

private lemma comm_F1_F4p {x y : G9} (hx : inF1 x) (hy : inF4p y) :
    inF8 ⁅x, y⁆ ∧ coord ⁅x, y⁆ 8 = coord x 1 * coord y 4 := by
  have hx0 : coord x 0 = 0 := hx
  obtain ⟨hf7, hc7⟩ := comm_F1_F3 hx hy.1
  rw [hy.2.2, mul_zero] at hc7
  refine ⟨⟨hf7, hc7⟩, ?_⟩
  rcases hy with ⟨⟨⟨hy0, hy1⟩, hy2⟩, hy3, hy5⟩
  rw [commutatorElement_def]
  change coord (gmul (gmul (gmul x y) (ginv x)) (ginv y)) 8 = _
  dsimp [gmul, ginv, ofParts, tail7, mulA, negA, expAd1, expAd2, cocycle12]
  rw [hx0, hy0, hy1, hy2, hy3, hy5]
  ring

/-- Exact generation of the lower central series terms `subF2, subF3, subF4p, subF6, subF7, subF8`,
identifying each as `⁅⊤, prev⁆` so every group automorphism preserves them. -/
private noncomputable def stepSub (S : Subgroup G9) : Subgroup G9 :=
  Subgroup.closure {z : G9 | ∃ x : G9, ∃ y ∈ S, ⁅x, y⁆ = z}

private lemma map_stepSub_le {α : G9 →* G9} {S : Subgroup G9}
    (hS : ∀ y ∈ S, α y ∈ S) : ∀ z ∈ stepSub S, α z ∈ stepSub S := by
  intro z hz
  refine Subgroup.closure_induction (p := fun w _ => α w ∈ stepSub S) ?_
    (by rw [map_one]; exact (stepSub S).one_mem)
    (fun _ _ _ _ h1 h2 => by rw [map_mul]; exact (stepSub S).mul_mem h1 h2)
    (fun _ _ h1 => by rw [map_inv]; exact (stepSub S).inv_mem h1) hz
  rintro _ ⟨x, y, hy, rfl⟩
  rw [map_commutatorElement]
  exact Subgroup.subset_closure ⟨α x, α y, hS y hy, rfl⟩

private lemma oneP_mem_F8 (t : ℝ) : oneP 8 t ∈ subF8 :=
  ⟨⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩, rfl⟩, rfl⟩, rfl⟩

private lemma oneP_mem_F7 (t : ℝ) : oneP 7 t ∈ subF7 :=
  ⟨⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩, rfl⟩, rfl⟩

private lemma oneP_mem_F6 (t : ℝ) : oneP 6 t ∈ subF6 :=
  ⟨⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩, rfl⟩

private lemma oneP_mem_F4p (t : ℝ) : oneP 4 t ∈ subF4p :=
  ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl, rfl⟩

private lemma oneP_mem_F3_3 (t : ℝ) : oneP 3 t ∈ subF3 := ⟨⟨rfl, rfl⟩, rfl⟩
private lemma oneP_mem_F3_5 (t : ℝ) : oneP 5 t ∈ subF3 := ⟨⟨rfl, rfl⟩, rfl⟩
private lemma oneP_mem_F2 (t : ℝ) : oneP 2 t ∈ subF2 := ⟨rfl, rfl⟩

private lemma comm_oneP_07 (t : ℝ) : ⁅oneP 0 1, oneP 7 t⁆ = oneP 8 t := by
  obtain ⟨hf8, hc8⟩ := comm_F0_F7 (oneP 0 1) (oneP_mem_F7 t)
  rcases hf8 with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3, h5⟩, h4⟩, h6⟩, h7⟩
  have h8 : coord ⁅oneP 0 1, oneP 7 t⁆ 8 = t := by rw [hc8]; simp [oneP]
  apply G9_ext; intro j
  fin_cases j <;> dsimp <;>
    (first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 |
      exact h7 | simpa [oneP] using h8)

private lemma comm_oneP_14 (t : ℝ) : ⁅oneP 1 1, oneP 4 t⁆ = oneP 8 t := by
  obtain ⟨hf8, hc8⟩ := comm_F1_F4p (show inF1 (oneP 1 1) from rfl) (oneP_mem_F4p t)
  rcases hf8 with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3, h5⟩, h4⟩, h6⟩, h7⟩
  have h8 : coord ⁅oneP 1 1, oneP 4 t⁆ 8 = t := by rw [hc8]; simp [oneP]
  apply G9_ext; intro j
  fin_cases j <;> dsimp <;>
    (first | exact h0 | exact h1 | exact h2 | exact h3 | exact h4 | exact h5 | exact h6 |
      exact h7 | simpa [oneP] using h8)

private lemma comm_oneP_15 (t : ℝ) : ⁅oneP 1 1, oneP 5 t⁆ = oneP 7 t := by
  rw [commutatorElement_def, oneP_inv, oneP_inv]
  apply G9_ext; intro j
  change coord (gmul (gmul (gmul (oneP 1 1) (oneP 5 t)) (oneP 1 (-1))) (oneP 5 (-t))) j =
    coord (oneP 7 t) j
  fin_cases j <;>
    dsimp [gmul, oneP, ofParts, tail7, mulA, expAd1, expAd2, cocycle12] <;> ring

private lemma stepSub_eq_ladder :
    stepSub ⊤ = subF2 ∧ stepSub subF2 = subF3 ∧ stepSub subF3 = subF4p ∧
    stepSub subF4p = subF6 ∧ stepSub subF6 = subF7 ∧ stepSub subF7 = subF8 := by
  have he8 : stepSub subF7 = subF8 := by
    apply le_antisymm
    · refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨x, y, hy, rfl⟩; exact (comm_F0_F7 x hy).1
    · intro g hg
      rcases hg with ⟨⟨⟨⟨⟨⟨h0, h1⟩, h2⟩, h3, h5⟩, h4⟩, h6⟩, h7⟩
      have hf := G9_factor g
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, oneP_zero, one_mul, mul_zero, sub_zero,
        add_zero] at hf
      rw [hf, ← comm_oneP_07 (coord g 8)]
      exact Subgroup.subset_closure ⟨oneP 0 1, oneP 7 (coord g 8), oneP_mem_F7 _, rfl⟩
  have hsub87 : subF8 ≤ stepSub subF6 := by
    rw [← he8]; refine Subgroup.closure_mono ?_
    rintro _ ⟨x, y, hy, rfl⟩; exact ⟨x, y, hy.1, rfl⟩
  have he7 : stepSub subF6 = subF7 := by
    apply le_antisymm
    · refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨x, y, hy, rfl⟩; exact (comm_F0_F6 x hy).1
    · intro g hg
      let c' := ⁅oneP 0 1, oneP 6 (coord g 7)⁆
      have hc'_mem : c' ∈ stepSub subF6 :=
        Subgroup.subset_closure ⟨oneP 0 1, oneP 6 _, oneP_mem_F6 _, rfl⟩
      obtain ⟨hc'f7, hc'7⟩ := comm_F0_F6 (oneP 0 1) (oneP_mem_F6 (coord g 7))
      have hc'7_eq : coord c' 7 = coord g 7 := by change coord ⁅_, _⁆ 7 = _; rw [hc'7]; simp [oneP]
      have hdiff : c'⁻¹ * g ∈ subF8 := by
        refine ⟨subF7.mul_mem (subF7.inv_mem hc'f7) hg, ?_⟩
        have hm := (mul_F3_coords (F3_inv hc'f7.1.1.1) hg.1.1.1).2.2.2.2.1
        have hi := (inv_F3_coords hc'f7.1.1.1).2.2.2.2.1
        linarith
      have : g = c' * (c'⁻¹ * g) := by simp
      rw [this]
      exact (stepSub subF6).mul_mem hc'_mem (hsub87 hdiff)
  have hsub76 : subF7 ≤ stepSub subF4p := by
    rw [← he7]; refine Subgroup.closure_mono ?_
    rintro _ ⟨x, y, hy, rfl⟩; exact ⟨x, y, hy.1, rfl⟩
  have he6 : stepSub subF4p = subF6 := by
    apply le_antisymm
    · refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨x, y, hy, rfl⟩; exact (comm_F0_F4p x hy).1
    · intro g hg
      let c := ⁅oneP 0 1, oneP 4 (coord g 6)⁆
      have hc_mem : c ∈ stepSub subF4p :=
        Subgroup.subset_closure ⟨oneP 0 1, oneP 4 _, oneP_mem_F4p _, rfl⟩
      obtain ⟨hcf6, hc6⟩ := comm_F0_F4p (oneP 0 1) (oneP_mem_F4p (coord g 6))
      have hc6_eq : coord c 6 = coord g 6 := by change coord ⁅_, _⁆ 6 = _; rw [hc6]; simp [oneP]
      have hdiff : c⁻¹ * g ∈ subF7 := by
        refine ⟨subF6.mul_mem (subF6.inv_mem hcf6) hg, ?_⟩
        have hm := (mul_F3_coords (F3_inv hcf6.1.1) hg.1.1).2.2.2.1
        have hi := (inv_F3_coords hcf6.1.1).2.2.2.1
        linarith
      rw [show g = c * (c⁻¹ * g) by simp]
      exact (stepSub subF4p).mul_mem hc_mem (hsub76 hdiff)
  have hsub64 : subF6 ≤ stepSub subF3 := by
    rw [← he6]; refine Subgroup.closure_mono ?_
    rintro _ ⟨x, y, hy, rfl⟩; exact ⟨x, y, hy.1, rfl⟩
  have he4p : stepSub subF3 = subF4p := by
    apply le_antisymm
    · refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨x, y, hy, rfl⟩; exact (comm_F0_F3 x hy).1
    · intro g hg
      let c := ⁅oneP 0 1, oneP 3 (coord g 4)⁆
      have hc_mem : c ∈ stepSub subF3 :=
        Subgroup.subset_closure ⟨oneP 0 1, oneP 3 _, oneP_mem_F3_3 _, rfl⟩
      obtain ⟨hcf4, hc4⟩ := comm_F0_F3 (oneP 0 1) (oneP_mem_F3_3 (coord g 4))
      have hc4_eq : coord c 4 = coord g 4 := by change coord ⁅_, _⁆ 4 = _; rw [hc4]; simp [oneP]
      have hdiff : c⁻¹ * g ∈ subF6 := by
        refine ⟨subF4p.mul_mem (subF4p.inv_mem hcf4) hg, ?_⟩
        have hm := (mul_F3_coords (F3_inv hcf4.1) hg.1).2.1
        have hi := (inv_F3_coords hcf4.1).2.1
        linarith
      rw [show g = c * (c⁻¹ * g) by simp]
      exact (stepSub subF3).mul_mem hc_mem (hsub64 hdiff)
  have hsub43 : subF4p ≤ stepSub subF2 := by
    rw [← he4p]; refine Subgroup.closure_mono ?_
    rintro _ ⟨x, y, hy, rfl⟩; exact ⟨x, y, hy.1, rfl⟩
  have he3 : stepSub subF2 = subF3 := by
    apply le_antisymm
    · refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨x, y, hy, rfl⟩; exact (comm_F0_F2 x hy).1
    · intro g hg
      let c3 := ⁅oneP 0 1, oneP 2 (coord g 3)⁆
      let c5 := ⁅oneP 1 1, oneP 2 (coord g 5)⁆
      have hc3_mem : c3 ∈ stepSub subF2 :=
        Subgroup.subset_closure ⟨oneP 0 1, oneP 2 _, oneP_mem_F2 _, rfl⟩
      have hc5_mem : c5 ∈ stepSub subF2 :=
        Subgroup.subset_closure ⟨oneP 1 1, oneP 2 _, oneP_mem_F2 _, rfl⟩
      obtain ⟨hc3f, hc33, hc35⟩ := comm_F0_F2 (oneP 0 1) (oneP_mem_F2 (coord g 3))
      obtain ⟨hc5f, hc53, hc55⟩ := comm_F0_F2 (oneP 1 1) (oneP_mem_F2 (coord g 5))
      have h33 : coord c3 3 = coord g 3 := by change coord ⁅_, _⁆ 3 = _; rw [hc33]; simp [oneP]
      have h35 : coord c3 5 = 0 := by change coord ⁅_, _⁆ 5 = _; rw [hc35]; simp [oneP]
      have h53 : coord c5 3 = 0 := by change coord ⁅_, _⁆ 3 = _; rw [hc53]; simp [oneP]
      have h55 : coord c5 5 = coord g 5 := by change coord ⁅_, _⁆ 5 = _; rw [hc55]; simp [oneP]
      let c := c3 * c5
      have hcf : c ∈ subF3 := subF3.mul_mem hc3f hc5f
      have hmc := mul_F3_coords hc3f hc5f
      have hdiff : c⁻¹ * g ∈ subF4p := by
        refine ⟨subF3.mul_mem (subF3.inv_mem hcf) hg, ?_, ?_⟩
        · linarith [(mul_F3_coords (F3_inv hcf) hg).1, (inv_F3_coords hcf).1, hmc.1]
        · linarith [(mul_F3_coords (F3_inv hcf) hg).2.2.1, (inv_F3_coords hcf).2.2.1, hmc.2.2.1]
      rw [show g = c * (c⁻¹ * g) by simp]
      exact (stepSub subF2).mul_mem ((stepSub subF2).mul_mem hc3_mem hc5_mem) (hsub43 hdiff)
  have hsub32 : subF3 ≤ stepSub ⊤ := by
    rw [← he3]; refine Subgroup.closure_mono ?_
    rintro _ ⟨x, y, _, rfl⟩; exact ⟨x, y, Subgroup.mem_top _, rfl⟩
  have he2 : stepSub ⊤ = subF2 := by
    apply le_antisymm
    · refine (Subgroup.closure_le _).mpr ?_
      rintro _ ⟨x, y, _, rfl⟩; exact (comm_F0_F0 x y).1
    · intro g hg
      let c := ⁅oneP 0 1, oneP 1 (coord g 2)⁆
      have hc_mem : c ∈ stepSub ⊤ :=
        Subgroup.subset_closure ⟨oneP 0 1, oneP 1 _, Subgroup.mem_top _, rfl⟩
      obtain ⟨hcf2, hc2⟩ := comm_F0_F0 (oneP 0 1) (oneP 1 (coord g 2))
      have hc2_eq : coord c 2 = coord g 2 := by change coord ⁅_, _⁆ 2 = _; rw [hc2]; simp [oneP]
      have hdiff : c⁻¹ * g ∈ subF3 := by
        refine ⟨subF2.mul_mem (subF2.inv_mem hcf2) hg, ?_⟩
        rw [mul_coord2_of_F1 hg.1, inv_coord2_of_F1 hcf2.1, hc2_eq, neg_add_cancel]
      rw [show g = c * (c⁻¹ * g) by simp]
      exact (stepSub ⊤).mul_mem hc_mem (hsub32 hdiff)
  exact ⟨he2, he3, he4p, he6, he7, he8⟩

/-- Characteristic characterization of `inF1`: `inF1 x ↔ ∀ y ∈ subF6, ⁅x, y⁆ = 1`. -/
private lemma inF1_iff_centralizes_F6 (x : G9) :
    inF1 x ↔ ∀ y ∈ subF6, ⁅x, y⁆ = 1 := by
  refine ⟨fun hx y hy => ?_, fun h => ?_⟩
  · have hx0 : coord x 0 = 0 := hx
    rcases (show inF6 y from hy) with ⟨⟨⟨⟨hy0, hy1⟩, hy2⟩, hy3, hy5⟩, hy4⟩
    rw [commutatorElement_def]
    apply G9_ext; intro j
    change coord (gmul (gmul (gmul x y) (ginv x)) (ginv y)) j = 0
    fin_cases j <;>
      (dsimp [gmul, ginv, ofParts, tail7, mulA, negA, expAd1, expAd2, cocycle12]
       try rw [hx0]
       try rw [hy0]
       try rw [hy1]
       try rw [hy2]
       try rw [hy3]
       try rw [hy4]
       try rw [hy5]
       ring)
  · have h1 := h (oneP 6 1) (oneP_mem_F6 1)
    have hc7 := (comm_F0_F6 x (oneP_mem_F6 1)).2
    rw [h1] at hc7
    simpa [inF1, oneP, show coord 1 7 = 0 from rfl] using hc7.symm

/-- Every continuous additive homomorphism `φ : ℝ →+ ℝ` is `φ t = φ 1 * t`. -/
private lemma real_addHom_eq_mul (φ : ℝ →+ ℝ) (hφ : Continuous φ) (t : ℝ) :
    φ t = φ 1 * t := by
  have hrat : ∀ q : ℚ, φ (q : ℝ) = φ 1 * (q : ℝ) := fun q => by
    have h1 := map_ratCast_smul φ ℚ ℝ q (1 : ℝ)
    simpa [smul_eq_mul, mul_comm] using h1
  have hfun : (φ : ℝ → ℝ) = fun s : ℝ => φ 1 * s :=
    Rat.denseRange_cast.equalizer hφ (continuous_const.mul continuous_id) (funext hrat)
  exact congrFun hfun t

/-- Any group automorphism of `G9` preserves `inF1, subF2, subF3, subF4p, subF6, subF7, subF8`. -/
private lemma aut_preserves_filtration {α : G9 →* G9} (hbij : Function.Bijective α) :
    (∀ x, inF1 x → inF1 (α x)) ∧
    (∀ x ∈ subF2, α x ∈ subF2) ∧
    (∀ x ∈ subF3, α x ∈ subF3) ∧
    (∀ x ∈ subF4p, α x ∈ subF4p) ∧
    (∀ x ∈ subF6, α x ∈ subF6) ∧
    (∀ x ∈ subF7, α x ∈ subF7) ∧
    (∀ x ∈ subF8, α x ∈ subF8) := by
  rcases stepSub_eq_ladder with ⟨he2, he3, he4p, he6, he7, he8⟩
  have h2 : ∀ x ∈ subF2, α x ∈ subF2 := by
    rw [← he2]; exact map_stepSub_le fun _ _ => Subgroup.mem_top _
  have h3 : ∀ x ∈ subF3, α x ∈ subF3 := by rw [← he3]; exact map_stepSub_le h2
  have h4p : ∀ x ∈ subF4p, α x ∈ subF4p := by rw [← he4p]; exact map_stepSub_le h3
  have h6 : ∀ x ∈ subF6, α x ∈ subF6 := by rw [← he6]; exact map_stepSub_le h4p
  have h7 : ∀ x ∈ subF7, α x ∈ subF7 := by rw [← he7]; exact map_stepSub_le h6
  have h8 : ∀ x ∈ subF8, α x ∈ subF8 := by rw [← he8]; exact map_stepSub_le h7
  let e : G9 ≃* G9 := MulEquiv.ofBijective α hbij
  have h6_inv : ∀ y ∈ subF6, e.symm y ∈ subF6 := by
    have h2' : ∀ x ∈ subF2, e.symm x ∈ subF2 := by
      rw [← he2]; exact map_stepSub_le (α := e.symm.toMonoidHom) fun _ _ => Subgroup.mem_top _
    have h3' : ∀ x ∈ subF3, e.symm x ∈ subF3 := by
      rw [← he3]; exact map_stepSub_le (α := e.symm.toMonoidHom) h2'
    have h4p' : ∀ x ∈ subF4p, e.symm x ∈ subF4p := by
      rw [← he4p]; exact map_stepSub_le (α := e.symm.toMonoidHom) h3'
    rw [← he6]; exact map_stepSub_le (α := e.symm.toMonoidHom) h4p'
  have h1 : ∀ x, inF1 x → inF1 (α x) := by
    intro x hx
    rw [inF1_iff_centralizes_F6] at hx ⊢
    intro y hy
    have hpre : e (e.symm y) = y := e.apply_symm_apply y
    change ⁅e x, y⁆ = 1
    rw [← hpre, ← map_commutatorElement, hx (e.symm y) (h6_inv y hy), map_one]
  exact ⟨h1, h2, h3, h4p, h6, h7, h8⟩

/-- Fundamental rigidity theorem: every continuous group automorphism `α` of `G9` has leading
entry `a₁ := coord (α (oneP 0 1)) 0 ∈ {1, -1}`, diagonal `coord (α (oneP 1 1)) 1 = a₁`, and
`∀ t : ℝ, coord (α (oneP 2 t)) 2 = t` (since `a₁² = 1`). -/
private lemma contAut_rigidity {α : G9 →* G9} (hbij : Function.Bijective α)
    (hcont : Continuous α) :
    let a1 := coord (α (oneP 0 1)) 0
    (a1 = 1 ∨ a1 = -1) ∧
    coord (α (oneP 1 1)) 1 = a1 ∧
    (∀ t : ℝ, coord (α (oneP 0 t)) 0 = a1 * t) ∧
    (∀ t : ℝ, coord (α (oneP 2 t)) 2 = t) := by
  obtain ⟨h1, h2, h3, h4p, h6, h7, h8⟩ := aut_preserves_filtration hbij
  set a1 : ℝ := coord (α (oneP 0 1)) 0
  set b2 : ℝ := coord (α (oneP 1 1)) 1
  -- Linearity on `oneP 0` and `oneP 1` and `oneP 2`.
  let φ0 : ℝ →+ ℝ :=
    { toFun := fun t => coord (α (oneP 0 t)) 0
      map_zero' := by rw [oneP_zero, map_one]; rfl
      map_add' := fun s t => by rw [oneP_add, map_mul, mul_coord0] }
  have hφ0 : ∀ t : ℝ, coord (α (oneP 0 t)) 0 = a1 * t :=
    real_addHom_eq_mul φ0 ((contDiff_coord 0).continuous.comp (hcont.comp (continuous_oneP 0)))
  let φ1 : ℝ →+ ℝ :=
    { toFun := fun t => coord (α (oneP 1 t)) 1
      map_zero' := by rw [oneP_zero, map_one]; rfl
      map_add' := fun s t => by rw [oneP_add, map_mul, mul_coord1] }
  have hφ1 : ∀ t : ℝ, coord (α (oneP 1 t)) 1 = b2 * t :=
    real_addHom_eq_mul φ1 ((contDiff_coord 1).continuous.comp (hcont.comp (continuous_oneP 1)))
  let φ2 : ℝ →+ ℝ :=
    { toFun := fun t => coord (α (oneP 2 t)) 2
      map_zero' := by rw [oneP_zero, map_one]; rfl
      map_add' := fun s t => by
        rw [oneP_add, map_mul, mul_coord2_of_F1 (h2 _ (oneP_mem_F2 t)).1] }
  have hφ2 : ∀ t : ℝ, coord (α (oneP 2 t)) 2 = coord (α (oneP 2 1)) 2 * t :=
    real_addHom_eq_mul φ2 ((contDiff_coord 2).continuous.comp (hcont.comp (continuous_oneP 2)))
  -- Both `a1 ≠ 0` and `b2 ≠ 0` by surjectivity of `α`.
  have ha1_ne : a1 ≠ 0 := by
    intro ha0
    obtain ⟨x, hx⟩ := hbij.2 (oneP 0 1)
    have hrem : inF1 ((oneP 0 (coord x 0))⁻¹ * x) := by
      simp [inF1, mul_coord0, inv_coord0, oneP]
    have hdecomp : x = oneP 0 (coord x 0) * ((oneP 0 (coord x 0))⁻¹ * x) := by simp
    have h0 : coord (α x) 0 = 0 := by
      rw [hdecomp, map_mul, mul_coord0, hφ0, ha0, zero_mul, zero_add, h1 _ hrem]
    rw [hx] at h0
    norm_num [oneP] at h0
  have hb2_ne : b2 ≠ 0 := by
    intro hb0
    obtain ⟨x, hx⟩ := hbij.2 (oneP 1 1)
    have hxF1 : inF1 x := by
      let e : G9 ≃* G9 := MulEquiv.ofBijective α hbij
      have h1' := (aut_preserves_filtration (α := e.symm.toMonoidHom) e.symm.bijective).1
      have : x = e.symm (oneP 1 1) := e.injective (by simpa [e] using hx)
      rw [this]; exact h1' (oneP 1 1) rfl
    have hrem : (oneP 1 (coord x 1))⁻¹ * x ∈ subF2 :=
      ⟨by rw [mul_coord0, inv_coord0, hxF1]; simp [oneP],
       by simp [mul_coord1, inv_coord1, oneP]⟩
    have hdecomp : x = oneP 1 (coord x 1) * ((oneP 1 (coord x 1))⁻¹ * x) := by simp
    have hc1 : coord (α x) 1 = 0 := by
      rw [hdecomp, map_mul, mul_coord1, hφ1, hb0, zero_mul, zero_add, (h2 _ hrem).2]
    rw [hx] at hc1
    norm_num [oneP] at hc1
  -- Helper: coordinates `3..8` are unchanged when multiplying by deeper filtration elements.
  have he1_F1 : inF1 (α (oneP 1 1)) := h1 (oneP 1 1) rfl
  -- (i) `coord (α (oneP 2 1)) 2 = a1 * b2` from `⁅oneP 0 1, oneP 1 1⁆ ≡ oneP 2 1 (mod subF3)`.
  have hd2 : coord (α (oneP 2 1)) 2 = a1 * b2 := by
    let c := ⁅oneP 0 1, oneP 1 1⁆
    obtain ⟨hcf2, hc2⟩ := comm_F0_F0 (oneP 0 1) (oneP 1 1)
    have hc2' : coord c 2 = 1 := by change coord ⁅_, _⁆ 2 = 1; rw [hc2]; simp [oneP]
    have hu : (oneP 2 1)⁻¹ * c ∈ subF3 :=
      ⟨subF2.mul_mem (subF2.inv_mem (oneP_mem_F2 1)) hcf2,
        by rw [mul_coord2_of_F1 hcf2.1, inv_coord2_of_F1 (x := oneP 2 1) rfl, hc2']; simp [oneP]⟩
    have hac : coord (α c) 2 = a1 * b2 := by
      rw [map_commutatorElement, (comm_F0_F0 _ _).2, he1_F1, mul_zero, sub_zero]
    have hsplit : α c = α (oneP 2 1) * α ((oneP 2 1)⁻¹ * c) := by rw [← map_mul]; simp
    rw [hsplit, mul_coord2_of_F1 (h3 _ hu).1.1, (h3 _ hu).2, add_zero] at hac
    exact hac
  -- (ii) `coord (α (oneP 3 1)) 3 = a1 ^ 2 * b2`.
  have hd3 : coord (α (oneP 3 1)) 3 = a1 ^ 2 * b2 := by
    let c := ⁅oneP 0 1, oneP 2 1⁆
    obtain ⟨hcf3, hc3, hc5⟩ := comm_F0_F2 (oneP 0 1) (oneP_mem_F2 1)
    have hu : (oneP 3 1)⁻¹ * c ∈ subF4p := by
      refine ⟨subF3.mul_mem (subF3.inv_mem (oneP_mem_F3_3 1)) hcf3, ?_, ?_⟩
      · have h3c : coord c 3 = 1 := by change coord ⁅_, _⁆ 3 = 1; rw [hc3]; simp [oneP]
        linarith [(mul_F3_coords (F3_inv (oneP_mem_F3_3 1)) hcf3).1,
          (inv_F3_coords (oneP_mem_F3_3 1)).1, show coord (oneP 3 1) 3 = 1 from rfl]
      · have h5c : coord c 5 = 0 := by change coord ⁅_, _⁆ 5 = 0; rw [hc5]; simp [oneP]
        linarith [(mul_F3_coords (F3_inv (oneP_mem_F3_3 1)) hcf3).2.2.1,
          (inv_F3_coords (oneP_mem_F3_3 1)).2.2.1, show coord (oneP 3 1) 5 = 0 from rfl]
    have hac : coord (α c) 3 = a1 ^ 2 * b2 := by
      rw [map_commutatorElement, (comm_F0_F2 _ (h2 _ (oneP_mem_F2 1))).2.1, hd2]; ring
    have hsplit : α c = α (oneP 3 1) * α ((oneP 3 1)⁻¹ * c) := by rw [← map_mul]; simp
    have hadd := (mul_F3_coords (h3 _ (oneP_mem_F3_3 1)) (h4p _ hu).1).1
    linarith [(h4p _ hu).2.1, show coord (α c) 3 = _ from hsplit ▸ hadd]
  -- (iii) `coord (α (oneP 5 1)) 5 = a1 * b2 ^ 2`.
  have hd5 : coord (α (oneP 5 1)) 5 = a1 * b2 ^ 2 := by
    let c := ⁅oneP 1 1, oneP 2 1⁆
    obtain ⟨hcf3, hc3, hc5⟩ := comm_F0_F2 (oneP 1 1) (oneP_mem_F2 1)
    have hu : (oneP 5 1)⁻¹ * c ∈ subF4p := by
      refine ⟨subF3.mul_mem (subF3.inv_mem (oneP_mem_F3_5 1)) hcf3, ?_, ?_⟩
      · have h3c : coord c 3 = 0 := by change coord ⁅_, _⁆ 3 = 0; rw [hc3]; simp [oneP]
        linarith [(mul_F3_coords (F3_inv (oneP_mem_F3_5 1)) hcf3).1,
          (inv_F3_coords (oneP_mem_F3_5 1)).1, show coord (oneP 5 1) 3 = 0 from rfl]
      · have h5c : coord c 5 = 1 := by change coord ⁅_, _⁆ 5 = 1; rw [hc5]; simp [oneP]
        linarith [(mul_F3_coords (F3_inv (oneP_mem_F3_5 1)) hcf3).2.2.1,
          (inv_F3_coords (oneP_mem_F3_5 1)).2.2.1, show coord (oneP 5 1) 5 = 1 from rfl]
    have hac : coord (α c) 5 = a1 * b2 ^ 2 := by
      rw [map_commutatorElement, (comm_F0_F2 _ (h2 _ (oneP_mem_F2 1))).2.2, hd2]; ring
    have hsplit : α c = α (oneP 5 1) * α ((oneP 5 1)⁻¹ * c) := by rw [← map_mul]; simp
    have hadd := (mul_F3_coords (h3 _ (oneP_mem_F3_5 1)) (h4p _ hu).1).2.2.1
    linarith [(h4p _ hu).2.2, show coord (α c) 5 = _ from hsplit ▸ hadd]
  -- (iv) `coord (α (oneP 4 1)) 4 = a1 ^ 3 * b2`.
  have hd4 : coord (α (oneP 4 1)) 4 = a1 ^ 3 * b2 := by
    let c := ⁅oneP 0 1, oneP 3 1⁆
    obtain ⟨hcf4, hc4⟩ := comm_F0_F3 (oneP 0 1) (oneP_mem_F3_3 1)
    have hu : (oneP 4 1)⁻¹ * c ∈ subF6 := by
      refine ⟨subF4p.mul_mem (subF4p.inv_mem (oneP_mem_F4p 1)) hcf4, ?_⟩
      have h4c : coord c 4 = 1 := by change coord ⁅_, _⁆ 4 = 1; rw [hc4]; simp [oneP]
      linarith [(mul_F3_coords (F3_inv (oneP_mem_F4p 1).1) hcf4.1).2.1,
        (inv_F3_coords (oneP_mem_F4p 1).1).2.1, show coord (oneP 4 1) 4 = 1 from rfl]
    have hac : coord (α c) 4 = a1 ^ 3 * b2 := by
      rw [map_commutatorElement, (comm_F0_F3 _ (h3 _ (oneP_mem_F3_3 1))).2, hd3]; ring
    have hsplit : α c = α (oneP 4 1) * α ((oneP 4 1)⁻¹ * c) := by rw [← map_mul]; simp
    have hadd := (mul_F3_coords (h4p _ (oneP_mem_F4p 1)).1 (h6 _ hu).1.1).2.1
    linarith [(h6 _ hu).2, show coord (α c) 4 = _ from hsplit ▸ hadd]
  -- (v) `coord (α (oneP 6 1)) 6 = a1 ^ 4 * b2`.
  have hd6 : coord (α (oneP 6 1)) 6 = a1 ^ 4 * b2 := by
    let c := ⁅oneP 0 1, oneP 4 1⁆
    obtain ⟨hcf6, hc6⟩ := comm_F0_F4p (oneP 0 1) (oneP_mem_F4p 1)
    have hu : (oneP 6 1)⁻¹ * c ∈ subF7 := by
      refine ⟨subF6.mul_mem (subF6.inv_mem (oneP_mem_F6 1)) hcf6, ?_⟩
      have h6c : coord c 6 = 1 := by change coord ⁅_, _⁆ 6 = 1; rw [hc6]; simp [oneP]
      linarith [(mul_F3_coords (F3_inv (oneP_mem_F6 1).1.1) hcf6.1.1).2.2.2.1,
        (inv_F3_coords (oneP_mem_F6 1).1.1).2.2.2.1, show coord (oneP 6 1) 6 = 1 from rfl]
    have hac : coord (α c) 6 = a1 ^ 4 * b2 := by
      rw [map_commutatorElement, (comm_F0_F4p _ (h4p _ (oneP_mem_F4p 1))).2, hd4]; ring
    have hsplit : α c = α (oneP 6 1) * α ((oneP 6 1)⁻¹ * c) := by rw [← map_mul]; simp
    have hadd := (mul_F3_coords (h6 _ (oneP_mem_F6 1)).1.1 (h7 _ hu).1.1.1).2.2.2.1
    linarith [(h7 _ hu).2, show coord (α c) 6 = _ from hsplit ▸ hadd]
  -- (vi) Two evaluations of `coord (α (oneP 7 1)) 7`: `a1 ^ 5 * b2` and `a1 * b2 ^ 3`.
  have hd7_a : coord (α (oneP 7 1)) 7 = a1 ^ 5 * b2 := by
    let c := ⁅oneP 0 1, oneP 6 1⁆
    obtain ⟨hcf7, hc7⟩ := comm_F0_F6 (oneP 0 1) (oneP_mem_F6 1)
    have hu : (oneP 7 1)⁻¹ * c ∈ subF8 := by
      refine ⟨subF7.mul_mem (subF7.inv_mem (oneP_mem_F7 1)) hcf7, ?_⟩
      have h7c : coord c 7 = 1 := by change coord ⁅_, _⁆ 7 = 1; rw [hc7]; simp [oneP]
      linarith [(mul_F3_coords (F3_inv (oneP_mem_F7 1).1.1.1) hcf7.1.1.1).2.2.2.2.1,
        (inv_F3_coords (oneP_mem_F7 1).1.1.1).2.2.2.2.1, show coord (oneP 7 1) 7 = 1 from rfl]
    have hac : coord (α c) 7 = a1 ^ 5 * b2 := by
      rw [map_commutatorElement, (comm_F0_F6 _ (h6 _ (oneP_mem_F6 1))).2, hd6]; ring
    have hsplit : α c = α (oneP 7 1) * α ((oneP 7 1)⁻¹ * c) := by rw [← map_mul]; simp
    have hadd := (mul_F3_coords (h7 _ (oneP_mem_F7 1)).1.1.1 (h8 _ hu).1.1.1.1).2.2.2.2.1
    linarith [(h8 _ hu).2, show coord (α c) 7 = _ from hsplit ▸ hadd]
  have hd7_b : coord (α (oneP 7 1)) 7 = a1 * b2 ^ 3 := by
    have h := congrArg (fun g => coord (α g) 7) (comm_oneP_15 1).symm
    change coord (α (oneP 7 1)) 7 = coord (α ⁅oneP 1 1, oneP 5 1⁆) 7 at h
    rw [map_commutatorElement, (comm_F1_F3 he1_F1 (h3 _ (oneP_mem_F3_5 1))).2, hd5] at h
    linarith [show b2 * (a1 * b2 ^ 2) = a1 * b2 ^ 3 by ring]
  -- (vii) Two evaluations of `coord (α (oneP 8 1)) 8`: `a1 ^ 6 * b2` and `a1 ^ 3 * b2 ^ 2`.
  have hd8_a : coord (α (oneP 8 1)) 8 = a1 ^ 6 * b2 := by
    have h := congrArg (fun g => coord (α g) 8) (comm_oneP_07 1).symm
    change coord (α (oneP 8 1)) 8 = coord (α ⁅oneP 0 1, oneP 7 1⁆) 8 at h
    rw [map_commutatorElement, (comm_F0_F7 _ (h7 _ (oneP_mem_F7 1))).2, hd7_a] at h
    linarith [show a1 * (a1 ^ 5 * b2) = a1 ^ 6 * b2 by ring]
  have hd8_b : coord (α (oneP 8 1)) 8 = a1 ^ 3 * b2 ^ 2 := by
    have h := congrArg (fun g => coord (α g) 8) (comm_oneP_14 1).symm
    change coord (α (oneP 8 1)) 8 = coord (α ⁅oneP 1 1, oneP 4 1⁆) 8 at h
    rw [map_commutatorElement, (comm_F1_F4p he1_F1 (h4p _ (oneP_mem_F4p 1))).2, hd4] at h
    linarith [show b2 * (a1 ^ 3 * b2) = a1 ^ 3 * b2 ^ 2 by ring]
  -- Deduce `b2 ^ 2 = a1 ^ 4` and `b2 = a1 ^ 3`, hence `a1 ^ 2 = 1` and `b2 = a1`!
  have hrel1 : b2 ^ 2 = a1 ^ 4 :=
    mul_left_cancel₀ ha1_ne (mul_right_cancel₀ hb2_ne (by linarith))
  have hrel2 : b2 = a1 ^ 3 :=
    mul_left_cancel₀ (pow_ne_zero 3 ha1_ne) (mul_right_cancel₀ hb2_ne (by linarith))
  have ha1_sq : a1 ^ 2 = 1 := by
    have h64 : a1 ^ 4 * (a1 ^ 2 - 1) = 0 := by
      have : a1 ^ 6 = a1 ^ 4 := by
        calc a1 ^ 6 = (a1 ^ 3) ^ 2 := by ring
          _ = b2 ^ 2 := by rw [hrel2]
          _ = a1 ^ 4 := hrel1
      linarith
    have := (mul_eq_zero.mp h64).resolve_left (pow_ne_zero 4 ha1_ne)
    linarith
  have ha1_pm : a1 = 1 ∨ a1 = -1 := sq_eq_one_iff.mp ha1_sq
  have hb2_eq : b2 = a1 := by rw [hrel2]; calc a1 ^ 3 = a1 ^ 2 * a1 := by ring
    _ = a1 := by rw [ha1_sq, one_mul]
  have hd2_one : coord (α (oneP 2 1)) 2 = 1 := by rw [hd2, hb2_eq, ← sq, ha1_sq]
  exact ⟨ha1_pm, hb2_eq, hφ0, fun t => by rw [hφ2 t, hd2_one, one_mul]⟩

/-- Additivity of the off-diagonal character `τ(α) := coord (α (oneP 1 1)) 2` on the index-2
subgroup of continuous automorphisms with `coord (α (oneP 0 1)) 0 = 1`. -/
private lemma tau_comp {α β : G9 →* G9}
    (hαb : Function.Bijective α) (hαc : Continuous α) (hα1 : coord (α (oneP 0 1)) 0 = 1)
    (hβb : Function.Bijective β) (hβc : Continuous β) :
    coord (β (α (oneP 1 1))) 2 = coord (β (oneP 1 1)) 2 + coord (α (oneP 1 1)) 2 := by
  obtain ⟨hαF1, _, _, _, _, _, _⟩ := aut_preserves_filtration hαb
  obtain ⟨_, hβF2, hβF3, _, _, _, _⟩ := aut_preserves_filtration hβb
  obtain ⟨_, hαb2, _, _⟩ := contAut_rigidity hαb hαc
  obtain ⟨_, _, _, hβd2⟩ := contAut_rigidity hβb hβc
  rw [hα1] at hαb2
  set τ : ℝ := coord (α (oneP 1 1)) 2
  let w : G9 := (oneP 1 1)⁻¹ * α (oneP 1 1)
  have hwF2 : w ∈ subF2 :=
    ⟨by rw [show coord w 0 = _ from mul_coord0 _ _, inv_coord0, hαF1 (oneP 1 1) rfl]; simp [oneP],
     by rw [show coord w 1 = _ from mul_coord1 _ _, inv_coord1, hαb2]; simp [oneP]⟩
  have hw2 : coord w 2 = τ := by
    change coord ((oneP 1 1)⁻¹ * α (oneP 1 1)) 2 = τ
    rw [mul_coord2_of_F1 (hαF1 (oneP 1 1) rfl), inv_coord2_of_F1 (x := oneP 1 1) rfl]
    simp [oneP, τ]
  let u : G9 := (oneP 2 τ)⁻¹ * w
  have huF3 : u ∈ subF3 :=
    ⟨subF2.mul_mem (subF2.inv_mem (oneP_mem_F2 τ)) hwF2, by
      change coord ((oneP 2 τ)⁻¹ * w) 2 = 0
      rw [mul_coord2_of_F1 hwF2.1, inv_coord2_of_F1 (x := oneP 2 τ) rfl, hw2]
      simp [oneP]⟩
  have hfac : α (oneP 1 1) = oneP 1 1 * oneP 2 τ * u := by simp [u, w, mul_assoc]
  rw [hfac, map_mul, map_mul, mul_coord2_of_F1 (hβF3 _ huF3).1.1, (hβF3 _ huF3).2, add_zero,
    mul_coord2_of_F1 (hβF2 _ (oneP_mem_F2 τ)).1, hβd2 τ]

/-- Multiplicativity of the sign `ε(α) := coord (α (oneP 0 1)) 0` under composition. -/
private lemma eps_comp {α β : G9 →* G9}
    (hβb : Function.Bijective β) (hβc : Continuous β) :
    coord (β (α (oneP 0 1))) 0 = coord (β (oneP 0 1)) 0 * coord (α (oneP 0 1)) 0 := by
  set a := coord (α (oneP 0 1)) 0
  have hrem : inF1 ((oneP 0 a)⁻¹ * α (oneP 0 1)) := by
    simp [inF1, mul_coord0, inv_coord0, oneP, a]
  have hfac : α (oneP 0 1) = oneP 0 a * ((oneP 0 a)⁻¹ * α (oneP 0 1)) := by simp
  obtain ⟨hβF1, _, _, _, _, _, _⟩ := aut_preserves_filtration hβb
  obtain ⟨_, _, hβ0, _⟩ := contAut_rigidity hβb hβc
  rw [hfac, map_mul, mul_coord0, hβ0 a, hβF1 _ hrem, add_zero]

/-! ### Part 4: Baire-category automatic continuity and non-existence of connected integrals -/

/-- Baire automatic point-continuity: if `X` is a nonempty Baire space, `f : G9 → K` is continuous
and injective into a `T2` space `K`, and `φ : X → G9` satisfies `Continuous (f ∘ φ)`, then `φ` is
continuous at some point `x₀ : X`. -/
private lemma exists_continuousAt_of_comp_injective
    {X K : Type*} [TopologicalSpace X] [BaireSpace X] [Nonempty X]
    [TopologicalSpace K] [T2Space K]
    {f : G9 → K} (hfc : Continuous f) (hfi : Function.Injective f)
    {φ : X → G9} (hφ : Continuous (f ∘ φ)) :
    ∃ x₀ : X, ContinuousAt φ x₀ := by
  let B : ℕ → Set (Euclidean 9) := fun n => Metric.closedBall (0 : Euclidean 9) (n : ℝ)
  let S : ℕ → Set X := fun n => (f ∘ φ) ⁻¹' (f '' B n)
  have hBcomp : ∀ n : ℕ, IsCompact (B n) := fun n => isCompact_closedBall 0 (n : ℝ)
  have hSclosed : ∀ n : ℕ, IsClosed (S n) := fun n =>
    ((hBcomp n).image hfc).isClosed.preimage hφ
  have hSuniv : (⋃ n : ℕ, S n) = Set.univ := by
    ext x
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, S, Set.mem_preimage, Function.comp_apply]
    let ux : Euclidean 9 := φ x
    obtain ⟨n, hn⟩ := exists_nat_ge (dist ux 0)
    exact ⟨n, ux, show dist ux 0 ≤ (n : ℝ) from hn, rfl⟩
  obtain ⟨n, x₀, hx₀⟩ := nonempty_interior_of_iUnion_of_closed hSclosed hSuniv
  have : CompactSpace (B n) := isCompact_iff_compactSpace.mp (hBcomp n)
  let fB : B n → f '' B n := fun u => ⟨f u.1, u.1, u.2, rfl⟩
  have hfB_bij : Function.Bijective fB :=
    ⟨fun u v h => Subtype.ext (hfi (congrArg Subtype.val h)),
     by rintro ⟨_, u, hu, rfl⟩; exact ⟨⟨u, hu⟩, rfl⟩⟩
  have hfB_cont : Continuous fB := (hfc.comp continuous_subtype_val).subtype_mk _
  let homeo : B n ≃ₜ f '' B n :=
    Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective fB hfB_bij) hfB_cont
  have hcontOn : ContinuousOn φ (S n) := by
    let ψ : S n → G9 := fun z => (homeo.symm ⟨(f ∘ φ) z.1, z.2⟩).1
    have hψ_cont : Continuous ψ :=
      (continuous_subtype_val : Continuous fun u : B n => (u.1 : Euclidean 9)).comp
        (homeo.symm.continuous.comp ((hφ.comp continuous_subtype_val).subtype_mk _))
    have hψ_eq : ∀ z : S n, ψ z = φ z.1 := fun z => by
      have happ : fB (homeo.symm ⟨(f ∘ φ) z.1, z.2⟩) = ⟨(f ∘ φ) z.1, z.2⟩ :=
        Equiv.ofBijective_apply_symm_apply fB hfB_bij _
      exact hfi (congrArg Subtype.val happ)
    rw [continuousOn_iff_continuous_domRestrict]
    exact hψ_cont.congr hψ_eq
  exact ⟨x₀, hcontOn.continuousAt (mem_interior_iff_mem_nhds.mp hx₀)⟩

/-- General topological-group obstruction: `G9` cannot be mapped by a continuous injective group
homomorphism onto `commutator K` for any connected, locally compact, Hausdorff topological group
`K` (in particular, `¬ AdmitsIntegral (d := 9) G9 true`, even for immersed subgroups). -/
private lemma not_connected_topological_integral
    (K : Type*) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    [T2Space K] [LocallyCompactSpace K] [ConnectedSpace K]
    (f : G9 →* K) (hfi : Function.Injective f) (hfr : f.range = commutator K)
    (hfc : Continuous f) : False := by
  have hnorm : f.range.Normal := by rw [hfr]; infer_instance
  have hconj_mem : ∀ (k : K) (x : G9), ∃ y : G9, f y = k * f x * k⁻¹ := fun k x =>
    hnorm.conj_mem (f x) ⟨x, rfl⟩ k
  -- Induced conjugation action `α : K → (G9 →* G9)` characterized by `f (α k x) = k f(x) k⁻¹`.
  let αFun (k : K) (x : G9) : G9 := (hconj_mem k x).choose
  have hα_spec : ∀ (k : K) (x : G9), f (αFun k x) = k * f x * k⁻¹ :=
    fun k x => (hconj_mem k x).choose_spec
  let α (k : K) : G9 →* G9 :=
    { toFun := αFun k
      map_one' := hfi (by rw [hα_spec, map_one, mul_one, mul_inv_cancel])
      map_mul' := fun x y => hfi (by
        rw [hα_spec, map_mul, map_mul, hα_spec, hα_spec]
        simp [mul_assoc]) }
  have hα_one : ∀ x : G9, α 1 x = x := fun x =>
    hfi (by change f (αFun 1 x) = f x; rw [hα_spec, one_mul, inv_one, mul_one])
  have hα_mul : ∀ (k₁ k₂ : K) (x : G9), α (k₁ * k₂) x = α k₁ (α k₂ x) := fun k₁ k₂ x =>
    hfi (by
      change f (αFun (k₁ * k₂) x) = f (αFun k₁ (αFun k₂ x))
      rw [hα_spec, hα_spec, hα_spec]
      simp [mul_assoc])
  have hα_bij : ∀ k : K, Function.Bijective (α k) := fun k =>
    ⟨fun x y h => by
      have := congrArg (α k⁻¹) h
      rwa [← hα_mul, ← hα_mul, inv_mul_cancel, hα_one, hα_one] at this,
     fun y => ⟨α k⁻¹ y, by rw [← hα_mul, mul_inv_cancel, hα_one]⟩⟩
  -- Step 1: For every `k : K`, `α k : G9 →* G9` is continuous (via Baire on `G9 = Euclidean 9`).
  have : ProperSpace (Euclidean 9) := FiniteDimensional.proper ℝ (Euclidean 9)
  have : LocallyCompactSpace G9 := ChartedSpace.locallyCompactSpace (Euclidean 9) G9
  have : BaireSpace G9 := BaireSpace.of_t2Space_locallyCompactSpace
  have : Nonempty G9 := ⟨1⟩
  have hα_cont : ∀ k : K, Continuous (α k) := fun k => by
    have hcomp : Continuous (f ∘ α k) := by
      have heq : f ∘ α k = fun x : G9 => k * f x * k⁻¹ := funext (hα_spec k)
      rw [heq]
      exact (continuous_const.mul hfc).mul continuous_const
    obtain ⟨x₀, hx₀⟩ := exists_continuousAt_of_comp_injective hfc hfi hcomp
    rw [continuous_iff_continuousAt]
    intro x
    have hshift : (α k : G9 → G9) = fun y => α k (x * x₀⁻¹) * α k (x₀ * x⁻¹ * y) := by
      funext y; rw [← map_mul]; simp [mul_assoc]
    rw [hshift]
    have hmul_cont : ContinuousAt (fun y : G9 => x₀ * x⁻¹ * y) x :=
      (continuous_const.mul continuous_id).continuousAt
    have hx₀' : ContinuousAt (α k) (x₀ * x⁻¹ * x) := by simpa [mul_assoc] using hx₀
    have hat : ContinuousAt (fun y : G9 => α k (x₀ * x⁻¹ * y)) x :=
      ContinuousAt.comp (g := α k) hx₀' hmul_cont
    exact continuousAt_const.mul hat
  -- Step 2: The sign map `ε k := coord (α k (oneP 0 1)) 0` is multiplicative, `±1`-valued, and
  -- continuous on `K` (via Baire on locally compact `T2` `K`), hence identically `1`.
  have : BaireSpace K := BaireSpace.of_t2Space_locallyCompactSpace
  let ε : K → ℝ := fun k => coord (α k (oneP 0 1)) 0
  have hε_one : ε 1 = 1 := by simp [ε, hα_one, oneP]
  have hε_mul : ∀ k₁ k₂ : K, ε (k₁ * k₂) = ε k₁ * ε k₂ := fun k₁ k₂ => by
    simp only [ε, hα_mul]
    exact eps_comp (hα_bij k₁) (hα_cont k₁)
  have hε_pm : ∀ k : K, ε k = 1 ∨ ε k = -1 := fun k =>
    (contAut_rigidity (hα_bij k) (hα_cont k)).1
  have hε_cont : Continuous ε := by
    let φ : K → G9 := fun k => α k (oneP 0 1)
    have hcomp : Continuous (f ∘ φ) := by
      have heq : f ∘ φ = fun k : K => k * f (oneP 0 1) * k⁻¹ :=
        funext fun k => hα_spec k (oneP 0 1)
      rw [heq]
      exact (continuous_id.mul continuous_const).mul continuous_inv
    obtain ⟨k₀, hk₀⟩ := exists_continuousAt_of_comp_injective hfc hfi hcomp
    have hε_k₀ : ContinuousAt ε k₀ :=
      (contDiff_coord 0).continuous.continuousAt.comp hk₀
    rw [continuous_iff_continuousAt]
    intro k
    have hshift : ε = fun k' => ε (k * k₀⁻¹) * ε (k₀ * k⁻¹ * k') := by
      funext k'; rw [← hε_mul]; simp [mul_assoc]
    rw [hshift]
    have hmul_c : ContinuousAt (fun k' : K => k₀ * k⁻¹ * k') k :=
      (continuous_const.mul continuous_id).continuousAt
    have hε_k₀' : ContinuousAt ε (k₀ * k⁻¹ * k) := by simpa [mul_assoc] using hε_k₀
    have hat : ContinuousAt (fun k' : K => ε (k₀ * k⁻¹ * k')) k :=
      ContinuousAt.comp (g := ε) hε_k₀' hmul_c
    exact continuousAt_const.mul hat
  have hε_eq_one : ∀ k : K, ε k = 1 := by
    let U : Set K := {k | ε k = 1}
    have hU_closed : IsClosed U := isClosed_eq hε_cont continuous_const
    have hUc_eq : Uᶜ = {k | ε k = -1} := by
      ext k
      simp only [U, Set.mem_compl_iff, Set.mem_ofPred_eq]
      rcases hε_pm k with h | h <;> simp [h] <;> norm_num
    have hUc_closed : IsClosed Uᶜ := hUc_eq ▸ isClosed_eq hε_cont continuous_const
    have hU_open : IsOpen U := isClosed_compl_iff.mp hUc_closed
    have hU_clopen : IsClopen U := ⟨hU_closed, hU_open⟩
    have hU_univ : U = Set.univ :=
      (isClopen_iff.mp hU_clopen).resolve_left (Set.nonempty_iff_ne_empty.mp ⟨1, hε_one⟩)
    intro k
    exact show k ∈ U by rw [hU_univ]; trivial
  -- Step 3: `τ k := coord (α k (oneP 1 1)) 2` is a group homomorphism `K →+ ℝ`, hence vanishes on
  -- `commutator K = f.range`, contradicting `τ (f (oneP 0 1)) = 1`.
  let τ : K → ℝ := fun k => coord (α k (oneP 1 1)) 2
  have hτ_one : τ 1 = 0 := by simp [τ, hα_one, oneP]
  have hτ_mul : ∀ k₁ k₂ : K, τ (k₁ * k₂) = τ k₁ + τ k₂ := fun k₁ k₂ => by
    simp only [τ, hα_mul]
    exact tau_comp (hα_bij k₂) (hα_cont k₂) (hε_eq_one k₂) (hα_bij k₁) (hα_cont k₁)
  have hτ_inv : ∀ k : K, τ k⁻¹ = -τ k := fun k => by
    have := hτ_mul k⁻¹ k
    rw [inv_mul_cancel, hτ_one] at this
    linarith
  have hτ_comm_zero : ∀ y ∈ commutator K, τ y = 0 := by
    rw [commutator_eq_closure]
    intro y hy
    refine Subgroup.closure_induction (p := fun z _ => τ z = 0) ?_ hτ_one
      (fun _ _ _ _ h1 h2 => by rw [hτ_mul, h1, h2, add_zero])
      (fun _ _ h1 => by rw [hτ_inv, h1, neg_zero]) hy
    rintro _ ⟨a, b, rfl⟩
    rw [commutatorElement_def, hτ_mul, hτ_mul, hτ_mul, hτ_inv, hτ_inv]
    ring
  have hmem : f (oneP 0 1) ∈ commutator K := by rw [← hfr]; exact ⟨oneP 0 1, rfl⟩
  have hzero : τ (f (oneP 0 1)) = 0 := hτ_comm_zero _ hmem
  have hinner : α (f (oneP 0 1)) (oneP 1 1) = oneP 0 1 * oneP 1 1 * (oneP 0 1)⁻¹ :=
    hfi (by
      change f (αFun (f (oneP 0 1)) (oneP 1 1)) = _
      rw [hα_spec, map_mul, map_mul, map_inv])
  have hone : τ (f (oneP 0 1)) = 1 := by
    simp only [τ, hinner, oneP_inv]
    change coord (gmul (gmul (oneP 0 1) (oneP 1 1)) (oneP 0 (-1))) 2 = 1
    dsimp [gmul, oneP, ofParts, tail7, mulA, expAd1, expAd2, cocycle12]
    ring
  linarith

/-- `G9` admits no connected Lie integral. -/
private lemma not_admitsIntegral_G9_true : ¬ AdmitsIntegral (d := 9) G9 true := by
  rintro ⟨e, H, hgrp, htop, hchart, ht2, _, hlie, hconn, f, hfi, hfr, hfsmooth⟩
  have : ConnectedSpace H := hconn rfl
  have : ProperSpace (Euclidean e) := FiniteDimensional.proper ℝ (Euclidean e)
  have : LocallyCompactSpace H := ChartedSpace.locallyCompactSpace (Euclidean e) H
  have : ContinuousMul H := ⟨(contMDiff_mul (model e) ∞ (G := H)).continuous⟩
  have : ContinuousInv H := ⟨(contMDiff_inv (model e) ∞ (G := H)).continuous⟩
  have : IsTopologicalGroup H := {}
  exact not_connected_topological_integral H f hfi hfr hfsmooth.continuous

end Counterexample

universe u in
/-- Sharper topological strengthening of the MathOverflow 462047 disproof: there exists a connected,
simply connected 9-dimensional real Lie group `G` that admits a (disconnected, 2-component) Lie
integral, admits no connected Lie integral, and in fact admits no continuous injective homomorphism
onto the derived subgroup `commutator K` of any connected, locally compact, Hausdorff topological
group `K`. -/
theorem mathoverflow_462047_strong :
    ∃ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : ChartedSpace (Euclidean 9) G)
      (_ : T2Space G) (_ : SecondCountableTopology G) (_ : LieGroup (model 9) ∞ G),
      SimplyConnectedSpace G ∧
      AdmitsIntegral (d := 9) G false ∧
      ¬ AdmitsIntegral (d := 9) G true ∧
      ∀ (K : Type u) [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
        [T2Space K] [LocallyCompactSpace K] [ConnectedSpace K] (f : G →* K),
        Function.Injective f → Continuous f → f.range ≠ commutator K :=
  ⟨G9, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, admitsIntegral_G9_false, not_admitsIntegral_G9_true,
    fun K _ _ _ _ _ _ f hfi hfc hfr => not_connected_topological_integral K f hfi hfr hfc⟩

/-- Disproof of MathOverflow 462047 (and Math Stack Exchange 4841998; Problem 10.20 of
Araújo–Cameron–Casolo–Matucci 2019): a connected, simply connected real Lie group that admits a
(disconnected) Lie-group integral need not admit any connected Lie-group integral. -/
theorem mathoverflow_462047 :
    ¬ (∀ (d : ℕ) (G : Type) [Group G] [TopologicalSpace G] [ChartedSpace (Euclidean d) G]
      [T2Space G] [SecondCountableTopology G]
      [LieGroup (model d) ∞ G],
      SimplyConnectedSpace G →
      AdmitsIntegral (d := d) G false → AdmitsIntegral (d := d) G true) := by
  intro H
  exact not_admitsIntegral_G9_true
    (H 9 G9 (inferInstance : SimplyConnectedSpace G9) admitsIntegral_G9_false)

end Mathoverflow462047

/-- Disproof of MathOverflow 462047 (and Mathematics Stack Exchange 4841998; Problem 10.20 of
Araújo, Cameron, Casolo, and Matucci 2019): a connected, simply connected real Lie group admitting
a disconnected Lie-group integral need not admit any connected Lie-group integral. -/
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_462047.main) :=
  Mathoverflow462047.mathoverflow_462047
