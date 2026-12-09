import OMAStatements.S_mo_418405

/-!
# Proof of OMA.S_mo_418405.main

Proves both parts of the Schur expansion for `∏ᵢⱼ (1 - z (xᵢ + yⱼ))^(-w)`:
1. For every `l ∈ labels m n d`, `l` is the `Tuple.sort`-ordered image of an injective
   shifted degree vector, hence strictly increasing (`StrictMono`).
2. Multiplying `productCoeff d w' x y` by `alternant x stair * alternant y stair`,
   expanding the two Vandermonde determinants over `Equiv.Perm (Fin m)` and
   `Equiv.Perm (Fin n)`, and using permutation invariance of `productCoeff` turns
   each `Atom m n d` contribution into `weight w a * alternant x (shifted _) * alternant y (shifted _)`.
   Non-regular atoms vanish by repeated columns, regular atoms normalize via
   `alternant x e = sortSign e * alternant x (sorted e)` and group into `labels m n d`,
   and nonzero Vandermonde denominators cancel in `CoordinateField m n`.
-/

namespace OMA.P_mo_418405

open Matrix Finset
open OMA.S_mo_418405

private lemma cell_coeff {K : Type*} [Field K] [CharZero K] (w u v : K) (r : ℕ) :
    PowerSeries.coeff r (cell w u v) =
      ∑ h : Fin (r + 1), cellWeight w r h.val * u ^ h.val * v ^ (r - h.val) := by
  rw [cell, PowerSeries.coeff_rescale, PowerSeries.binomialSeries_coeff, smul_eq_mul, mul_one,
    neg_eq_neg_one_mul, mul_pow, mul_right_comm, add_pow, Finset.mul_sum,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [cellWeight]
  ring

private lemma productCoeff_eq_sum_atom {K : Type*} [Field K] [CharZero K] {m n : ℕ}
    (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K) :
    productCoeff d w x y =
      ∑ a : Atom m n d, weight w a * (∏ p : Fin m, x p ^ rowDegree a p) *
        (∏ q : Fin n, y q ^ colDegree a q) := by
  unfold productCoeff
  rw [PowerSeries.coeff_prod]
  have hterm :
      (∑ k ∈ Finset.finsuppAntidiag (Finset.univ : Finset (Grid m n)) d,
        ∏ i : Grid m n, PowerSeries.coeff (k i) (cell w (x i.1) (y i.2))) =
      ∑ k : ↥(degreeGrids m n d),
        ∑ g : (i : Grid m n) → Fin (k.val i + 1),
          ∏ i : Grid m n,
            cellWeight w (k.val i) (g i).val * x i.1 ^ (g i).val *
              y i.2 ^ (k.val i - (g i).val) := by
    rw [← Finset.sum_coe_sort (Finset.finsuppAntidiag (Finset.univ : Finset (Grid m n)) d)]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp_rw [cell_coeff, Fintype.prod_sum]
  rw [hterm]
  let gterm : Atom m n d → K := fun a =>
    ∏ i : Grid m n,
      cellWeight w (a.1.val i) (a.2 i).val * x i.1 ^ (a.2 i).val *
        y i.2 ^ (a.1.val i - (a.2 i).val)
  have hsig :
      (∑ k : ↥(degreeGrids m n d),
        ∑ g : (i : Grid m n) → Fin (k.val i + 1), gterm ⟨k, g⟩) =
      ∑ a : Atom m n d, gterm a :=
    (Fintype.sum_sigma gterm).symm
  rw [hsig]
  refine Finset.sum_congr rfl fun a _ => ?_
  dsimp only [gterm]
  simp only [Finset.prod_mul_distrib]
  have hx : (∏ i : Grid m n, x i.1 ^ (a.2 i).val) = ∏ p : Fin m, x p ^ rowDegree a p := by
    rw [Fintype.prod_prod_type]
    refine Finset.prod_congr rfl fun p _ => ?_
    exact Finset.prod_pow_eq_pow_sum Finset.univ (fun q : Fin n => (a.2 (p, q)).val) (x p)
  have hy : (∏ i : Grid m n, y i.2 ^ (a.1.val i - (a.2 i).val)) =
      ∏ q : Fin n, y q ^ colDegree a q := by
    rw [Fintype.prod_prod_type_right]
    refine Finset.prod_congr rfl fun q _ => ?_
    exact Finset.prod_pow_eq_pow_sum Finset.univ
      (fun p : Fin m => a.1.val (p, q) - (a.2 (p, q)).val) (y q)
  rw [hx, hy]
  rfl

private lemma productCoeff_perm {K : Type*} [Field K] [CharZero K] {m n : ℕ}
    (d : ℕ) (w : K) (x : Fin m → K) (y : Fin n → K)
    (σ : Equiv.Perm (Fin m)) (τ : Equiv.Perm (Fin n)) :
    productCoeff d w (x ∘ σ) (y ∘ τ) = productCoeff d w x y := by
  unfold productCoeff
  congr 1
  exact Fintype.prod_equiv (Equiv.prodCongr σ τ) _ _ (fun _ => rfl)

private lemma map_sgn {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (f : ℂ →+* K) (σ : Equiv.Perm (Fin n)) :
    f (sgn σ) = sgn σ := by
  simp [sgn]

private lemma sgn_mul_self {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (σ : Equiv.Perm (Fin n)) :
    (sgn σ : K) * sgn σ = 1 := by
  have h : ((Equiv.Perm.sign σ : ℤˣ) : ℤ) * ((Equiv.Perm.sign σ⁻¹ : ℤˣ) : ℤ) = 1 := by
    rw [map_inv]
    exact_mod_cast (Equiv.Perm.sign σ).mul_inv
  rw [Equiv.Perm.sign_inv] at h
  simp only [sgn]
  exact_mod_cast h

private lemma alternant_eq_sum {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (x : Fin n → K) (e : Fin n → ℕ) :
    alternant x e = ∑ σ : Equiv.Perm (Fin n), sgn σ * ∏ i : Fin n, x (σ i) ^ e i := by
  rw [alternant, Matrix.det_apply']
  rfl

private lemma alternant_eq_zero_of_not_inj {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (x : Fin n → K) {e : Fin n → ℕ} (h : ¬ Function.Injective e) :
    alternant x e = 0 := by
  rw [Function.Injective] at h
  push Not at h
  obtain ⟨i, j, hij, hne⟩ := h
  exact Matrix.det_zero_of_column_eq hne (fun k => by simp [hij])

private lemma alternant_sorted {K : Type*} [Field K] [CharZero K] {n : ℕ}
    (x : Fin n → K) (e : Fin n → ℕ) :
    alternant x e = sortSign e * alternant x (sorted e) := by
  have hsub :
      (Matrix.of fun i j => x i ^ sorted e j) =
        (Matrix.of fun i j => x i ^ e j).submatrix id (Tuple.sort e) := rfl
  have hdet : alternant x (sorted e) = sgn (Tuple.sort e) * alternant x e := by
    rw [alternant, hsub, Matrix.det_permute', alternant, sgn]
  have hsign : sortSign e * sgn (Tuple.sort e) = (1 : K) := by
    change sgn (Tuple.sort e)⁻¹ * sgn (Tuple.sort e) = 1
    rw [sgn, Equiv.Perm.sign_inv]
    exact sgn_mul_self (Tuple.sort e)
  calc
    alternant x e = (sortSign e * sgn (Tuple.sort e)) * alternant x e := by rw [hsign, one_mul]
    _ = sortSign e * (sgn (Tuple.sort e) * alternant x e) := mul_assoc _ _ _
    _ = sortSign e * alternant x (sorted e) := by rw [← hdet]

private lemma map_weight {K : Type*} [Field K] [CharZero K] {m n d : ℕ}
    (f : ℂ →+* K) (w : ℂ) (a : Atom m n d) :
    f (weight w a) = weight (f w) a := by
  unfold weight cellWeight
  simp only [map_prod, map_mul, map_pow, map_neg, map_one, map_natCast, Ring.map_choose]

private lemma map_signedWeight {K : Type*} [Field K] [CharZero K] {m n d : ℕ}
    (f : ℂ →+* K) (w : ℂ) (a : Atom m n d) :
    f (signedWeight w a) =
      weight (f w) a * sortSign (shifted (rowDegree a)) * sortSign (shifted (colDegree a)) := by
  unfold signedWeight
  simp only [map_mul, map_weight, sortSign, map_sgn]

private lemma variableAt_injective (m n : ℕ) : Function.Injective (@variableAt m n) := by
  intro i j hij
  have hmv : MvPolynomial.X i = (MvPolynomial.X j : CoordinateRing m n) :=
    IsFractionRing.injective (CoordinateRing m n) (CoordinateField m n) hij
  have hcoeff := congrArg (MvPolynomial.coeff (Finsupp.single i (1 : ℕ))) hmv
  simp only [MvPolynomial.coeff_X] at hcoeff
  by_contra hne
  have hsing : Finsupp.single j (1 : ℕ) ≠ Finsupp.single i (1 : ℕ) := by
    intro h
    exact hne (Finsupp.single_left_inj (by decide : (1 : ℕ) ≠ 0) |>.mp h.symm)
  simp [hsing] at hcoeff

private lemma alternant_stair_ne_zero {m n : ℕ}
    {k : ℕ} (f : Fin k → CoordinateField m n) (hf : Function.Injective f) :
    alternant f stair ≠ 0 := by
  have hv : alternant f stair = (Matrix.vandermonde f).det := by
    rw [alternant]
    congr 1
  rw [hv, Matrix.det_vandermonde]
  refine Finset.prod_ne_zero_iff.mpr fun i _ => ?_
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hne : j ≠ i := ne_of_gt (Finset.mem_Ioi.mp hj)
  exact sub_ne_zero.mpr fun heq => hne (hf heq)

private lemma core_atom_identity {K : Type*} [Field K] [CharZero K] {m n : ℕ}
    (d : ℕ) (w' : K) (x : Fin m → K) (y : Fin n → K) :
    alternant x stair * alternant y stair * productCoeff d w' x y =
      ∑ a : Atom m n d, weight w' a * alternant x (shifted (rowDegree a)) *
        alternant y (shifted (colDegree a)) := by
  rw [alternant_eq_sum x stair, alternant_eq_sum y stair, Finset.sum_mul, Finset.sum_mul]
  have hterm : ∀ σ : Equiv.Perm (Fin m),
      (sgn σ * ∏ p : Fin m, x (σ p) ^ stair p) *
        (∑ τ : Equiv.Perm (Fin n), sgn τ * ∏ q : Fin n, y (τ q) ^ stair q) *
        productCoeff d w' x y =
      ∑ a : Atom m n d,
        ∑ τ : Equiv.Perm (Fin n),
          weight w' a *
            (sgn σ * ∏ p : Fin m, x (σ p) ^ shifted (rowDegree a) p) *
            (sgn τ * ∏ q : Fin n, y (τ q) ^ shifted (colDegree a) q) := by
    intro σ
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    have hinner : ∀ τ : Equiv.Perm (Fin n),
        (sgn σ * ∏ p : Fin m, x (σ p) ^ stair p) *
          (sgn τ * ∏ q : Fin n, y (τ q) ^ stair q) *
          productCoeff d w' x y =
        ∑ a : Atom m n d,
          weight w' a *
            (sgn σ * ∏ p : Fin m, x (σ p) ^ shifted (rowDegree a) p) *
            (sgn τ * ∏ q : Fin n, y (τ q) ^ shifted (colDegree a) q) := by
      intro τ
      rw [← productCoeff_perm d w' x y σ τ, productCoeff_eq_sum_atom, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      have hpx : (∏ p : Fin m, x (σ p) ^ stair p) * (∏ p : Fin m, x (σ p) ^ rowDegree a p) =
          ∏ p : Fin m, x (σ p) ^ shifted (rowDegree a) p := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        rw [← pow_add]
        rfl
      have hpy : (∏ q : Fin n, y (τ q) ^ stair q) * (∏ q : Fin n, y (τ q) ^ colDegree a q) =
          ∏ q : Fin n, y (τ q) ^ shifted (colDegree a) q := by
        rw [← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun q _ => ?_
        rw [← pow_add]
        rfl
      calc
        (sgn σ * ∏ p : Fin m, x (σ p) ^ stair p) *
            (sgn τ * ∏ q : Fin n, y (τ q) ^ stair q) *
            (weight w' a * (∏ p : Fin m, x (σ p) ^ rowDegree a p) *
              (∏ q : Fin n, y (τ q) ^ colDegree a q))
            = weight w' a *
                (sgn σ * ((∏ p : Fin m, x (σ p) ^ stair p) *
                  (∏ p : Fin m, x (σ p) ^ rowDegree a p))) *
                (sgn τ * ((∏ q : Fin n, y (τ q) ^ stair q) *
                  (∏ q : Fin n, y (τ q) ^ colDegree a q))) := by ring
        _ = weight w' a * (sgn σ * ∏ p : Fin m, x (σ p) ^ shifted (rowDegree a) p) *
              (sgn τ * ∏ q : Fin n, y (τ q) ^ shifted (colDegree a) q) := by rw [hpx, hpy]
    exact Finset.sum_congr rfl (fun τ _ => hinner τ)
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  have hfact :
      (∑ σ : Equiv.Perm (Fin m), ∑ τ : Equiv.Perm (Fin n),
        weight w' a * (sgn σ * ∏ p : Fin m, x (σ p) ^ shifted (rowDegree a) p) *
          (sgn τ * ∏ q : Fin n, y (τ q) ^ shifted (colDegree a) q)) =
      weight w' a * (∑ σ : Equiv.Perm (Fin m), sgn σ * ∏ p : Fin m, x (σ p) ^ shifted (rowDegree a) p) *
        (∑ τ : Equiv.Perm (Fin n), sgn τ * ∏ q : Fin n, y (τ q) ^ shifted (colDegree a) q) := by
    have h1 : ∀ σ : Equiv.Perm (Fin m),
        (∑ τ : Equiv.Perm (Fin n),
          weight w' a * (sgn σ * ∏ p : Fin m, x (σ p) ^ shifted (rowDegree a) p) *
            (sgn τ * ∏ q : Fin n, y (τ q) ^ shifted (colDegree a) q)) =
        (weight w' a * (sgn σ * ∏ p : Fin m, x (σ p) ^ shifted (rowDegree a) p)) *
          (∑ τ : Equiv.Perm (Fin n), sgn τ * ∏ q : Fin n, y (τ q) ^ shifted (colDegree a) q) :=
      fun σ => (Finset.mul_sum _ _ _).symm
    simp_rw [h1, ← Finset.sum_mul, ← Finset.mul_sum]
  rw [hfact, ← alternant_eq_sum, ← alternant_eq_sum]

theorem main : ∀ (m n d : ℕ) (w : ℂ),
    (∀ l ∈ labels m n d, StrictMono l.1 ∧ StrictMono l.2) ∧
    productCoeff d (algebraMap ℂ (CoordinateField m n) w) (xvar m n) (yvar m n) =
      ∑ l ∈ labels m n d, algebraMap ℂ (CoordinateField m n) (schurCoeff d w l) *
        schur (xvar m n) l.1 * schur (yvar m n) l.2 := by
  intro m n d w
  constructor
  · intro l hl
    simp only [labels, Finset.mem_image, terms, Finset.mem_filter, Finset.mem_univ,
      true_and] at hl
    rcases hl with ⟨a, ⟨hrow, hcol⟩, rfl⟩
    exact ⟨(Tuple.monotone_sort _).strictMono_of_injective (hrow.comp (Tuple.sort _).injective),
      (Tuple.monotone_sort _).strictMono_of_injective (hcol.comp (Tuple.sort _).injective)⟩
  · let K := CoordinateField m n
    let w' : K := algebraMap ℂ K w
    let x := xvar m n
    let y := yvar m n
    have hcore := core_atom_identity d w' x y
    have hsplit_atom :
        (∑ a : Atom m n d, weight w' a * alternant x (shifted (rowDegree a)) *
          alternant y (shifted (colDegree a))) =
        ∑ a ∈ terms m n d, algebraMap ℂ K (signedWeight w a) *
          alternant x (label a).1 * alternant y (label a).2 := by
      have hsub := Finset.sum_subset (Finset.subset_univ (terms m n d))
        (f := fun a : Atom m n d =>
          weight w' a * alternant x (shifted (rowDegree a)) * alternant y (shifted (colDegree a)))
        (by
          intro a _ ha
          simp only [terms, Finset.mem_filter, Finset.mem_univ, true_and, regular] at ha
          by_cases hrow : Function.Injective (shifted (rowDegree a))
          · have hcol : ¬ Function.Injective (shifted (colDegree a)) := fun h => ha ⟨hrow, h⟩
            rw [alternant_eq_zero_of_not_inj y hcol, mul_zero]
          · rw [alternant_eq_zero_of_not_inj x hrow, mul_zero, zero_mul])
      rw [← hsub]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [alternant_sorted x (shifted (rowDegree a)),
        alternant_sorted y (shifted (colDegree a)), map_signedWeight]
      dsimp only [label]
      ring
    have hgroup :
        (∑ a ∈ terms m n d, algebraMap ℂ K (signedWeight w a) *
          alternant x (label a).1 * alternant y (label a).2) =
        ∑ l ∈ labels m n d, algebraMap ℂ K (schurCoeff d w l) *
          alternant x l.1 * alternant y l.2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := terms m n d) (t := labels m n d)
        (g := label) (fun a ha => Finset.mem_image_of_mem label ha)]
      refine Finset.sum_congr rfl fun l _ => ?_
      have hin : ∀ a ∈ (terms m n d).filter (fun a => label a = l),
          algebraMap ℂ K (signedWeight w a) * alternant x (label a).1 * alternant y (label a).2 =
            algebraMap ℂ K (signedWeight w a) * alternant x l.1 * alternant y l.2 := by
        intro a ha
        rw [(Finset.mem_filter.mp ha).2]
      rw [Finset.sum_congr rfl hin, ← Finset.sum_mul, ← Finset.sum_mul, schurCoeff, map_sum]
    have hx_ne : alternant x stair ≠ 0 :=
      alternant_stair_ne_zero x (fun i j h => Sum.inl.inj (variableAt_injective m n h))
    have hy_ne : alternant y stair ≠ 0 :=
      alternant_stair_ne_zero y (fun i j h => Sum.inr.inj (variableAt_injective m n h))
    have hden : alternant x stair * alternant y stair ≠ 0 := mul_ne_zero hx_ne hy_ne
    apply mul_left_cancel₀ hden
    rw [hcore, hsplit_atom, hgroup, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ => ?_
    unfold schur
    rw [div_eq_mul_inv, div_eq_mul_inv]
    symm
    calc
      alternant x stair * alternant y stair *
          (algebraMap ℂ K (schurCoeff d w l) * (alternant x l.1 * (alternant x stair)⁻¹) *
            (alternant y l.2 * (alternant y stair)⁻¹))
          = algebraMap ℂ K (schurCoeff d w l) * alternant x l.1 * alternant y l.2 *
              ((alternant x stair * (alternant x stair)⁻¹) *
                (alternant y stair * (alternant y stair)⁻¹)) := by ring
      _ = algebraMap ℂ K (schurCoeff d w l) * alternant x l.1 * alternant y l.2 := by
            rw [mul_inv_cancel₀ hx_ne, mul_inv_cancel₀ hy_ne, mul_one, mul_one]

end OMA.P_mo_418405

theorem OMA.solution : type_of% @OMA.S_mo_418405.main :=
  OMA.P_mo_418405.main
