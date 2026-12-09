import OMAReductions.R_wpc_k_server_conjecture_R1
import Mathlib

/-!
# Finite Determinantal Representation of k-Server Work Functions

Proves `OMA.R_wpc_k_server_conjecture_R1.H1` (Theorem 2.4 of Coester–Koutsoupias–Zbysiński):
for every finite metric space `M`, `k ≥ 1`, initial configuration `initial`, work function `W`,
and request history `h : List M`, there exists a valued field `(K, v)` (constructed inductively
as a Hahn series field `HahnSeries ℝ F` with `HahnSeries.addVal ℝ F`) and vectors
`q : M → Fin k → Fin k → K` such that:
- canonical tags (`tag = id`) satisfy `v (det (q (X i) i l)) = W h X`, and
- arbitrary tags `tag : Fin k → Fin k` satisfy `W h X ≤ v (det (q (X i) (tag i) l))`.

Architecture:
1. `KServerDetUpdate`: exact row-update determinant identity (`det_row_update_eq_sum_updateCol`),
   functorial Hahn-series ring homomorphisms preserving `addVal`, and multivariate-polynomial
   non-cancellation lemmas (`base_det_coeff_ne_zero`, `step_sum_coeff_ne_zero`).
2. `KServerMain`: induction on `h` via `List.reverseRecOn` constructing `(F, q)` at each step.
-/

/-
# Determinantal Row-Update Identity and Hahn-Series Non-Cancellation Lemmas

Provides the algebraic core for the finite determinantal representation of $k$-server work
functions (`wpc-k-server-conjecture.R1.H1`):
1. `det_row_update_eq_sum_updateCol`: exact determinant identity for projecting out a vector `u`
   and replacing row `l₀` by `u l₀ * α i`.
2. `mapRingHom` and valuation preservation for `HahnSeries ℝ F`.
3. `MvPolynomial` non-cancellation lemmas for both the base case (`h = []`) and the inductive
   step (`h ↦ h ++ [r]`).
-/

namespace KServerDetUpdate

/- ## Section 1: Exact Matrix Determinant Row-Update Identity -/

/-- Replacing row `l₀` of `A` by `u l₀ * α i` and subtracting `(u l / u l₀) * row l₀` from every
other row `l ≠ l₀` yields the exact determinant `∑ j, α j * (A.updateCol j u).det`. -/
theorem det_row_update_eq_sum_updateCol {K : Type*} [Field K] {k : ℕ}
    (l₀ : Fin k) (A : Matrix (Fin k) (Fin k) K) (u : Fin k → K) (hu : u l₀ ≠ 0)
    (α : Fin k → K) :
    (Matrix.of (fun l i =>
      if l = l₀ then u l₀ * α i
      else A l i - (u l / u l₀) * A l₀ i)).det =
    ∑ j : Fin k, α j * (A.updateCol j u).det := by
  classical
  -- Step 1: Let `B₀` agree with `B` on rows `l ≠ l₀` and be `0` on row `l₀`.
  let B₀ : Matrix (Fin k) (Fin k) K :=
    Matrix.of (fun l i => if l = l₀ then 0 else A l i - (u l / u l₀) * A l₀ i)
  let B : Matrix (Fin k) (Fin k) K :=
    Matrix.of (fun l i => if l = l₀ then u l₀ * α i else A l i - (u l / u l₀) * A l₀ i)
  have hB_eq : B = B₀.updateRow l₀ (∑ j : Fin k, α j • fun i : Fin k => if i = j then u l₀ else 0) := by
    ext l i
    by_cases hl : l = l₀
    · subst hl
      simp [B, B₀, Matrix.updateRow_self, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
    · simp [B, B₀, hl]
  rw [show Matrix.of (fun l i =>
      if l = l₀ then u l₀ * α i
      else A l i - (u l / u l₀) * A l₀ i) = B from rfl, hB_eq]
  have hsum_det : (B₀.updateRow l₀ (∑ j : Fin k, α j • fun i : Fin k => if i = j then u l₀ else 0)).det =
      ∑ j : Fin k, (B₀.updateRow l₀ (α j • fun i : Fin k => if i = j then u l₀ else 0)).det := by
    have hgen : ∀ s : Finset (Fin k),
        (B₀.updateRow l₀ (∑ j ∈ s, α j • fun i : Fin k => if i = j then u l₀ else 0)).det =
          ∑ j ∈ s, (B₀.updateRow l₀ (α j • fun i : Fin k => if i = j then u l₀ else 0)).det := by
      intro s
      induction s using Finset.induction_on with
      | empty =>
        rw [Finset.sum_empty, Finset.sum_empty]
        exact Matrix.det_eq_zero_of_row_eq_zero l₀ (by simp)
      | insert j s hj ih =>
        rw [Finset.sum_insert hj, Finset.sum_insert hj, Matrix.det_updateRow_add, ih]
    exact hgen Finset.univ
  rw [hsum_det]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Matrix.det_updateRow_smul]
  congr 1
  -- Step 2: Show `(B₀.updateRow l₀ (fun i => if i = j then u l₀ else 0)).det = (A.updateCol j u).det`
  -- using the unitriangular elimination matrix `E` with `E.det = 1`.
  let E : Matrix (Fin k) (Fin k) K :=
    Matrix.of (fun l m => (if l = m then (1 : K) else 0) - if l ≠ l₀ ∧ m = l₀ then u l / u l₀ else 0)
  have hE_det : E.det = 1 := by
    rw [Matrix.det_apply]
    rw [Finset.sum_eq_single (1 : Equiv.Perm (Fin k))]
    · simp only [Equiv.Perm.sign_one, one_smul, Equiv.Perm.coe_one, id_eq]
      apply Finset.prod_eq_one
      intro l _
      by_cases hl : l = l₀ <;> simp [E, hl]
    · intro σ _ hσ
      -- Since `σ ≠ 1`, there is some `i ≠ l₀` with `σ i ≠ i` (else `∀ i ≠ l₀, σ i = i` forces `σ l₀ = l₀`).
      have hzero : ∃ i : Fin k, E (σ i) i = 0 := by
        by_contra hall
        push Not at hall
        have hfix : ∀ i : Fin k, i ≠ l₀ → σ i = i := by
          intro i hi
          by_contra hne
          exact hall i (by simp [E, hne, hi])
        have hfix0 : σ l₀ = l₀ := by
          by_contra hne
          have h1 := hfix (σ l₀) hne
          exact hne (σ.injective h1)
        exact hσ (Equiv.ext fun i => if hi : i = l₀ then hi ▸ hfix0 else hfix i hi)
      obtain ⟨i, hi⟩ := hzero
      have hprod0 : ∏ j : Fin k, E (σ j) j = 0 := Finset.prod_eq_zero (Finset.mem_univ i) hi
      rw [hprod0, smul_zero]
    · intro h1; exact absurd (Finset.mem_univ 1) h1
  let Cj : Matrix (Fin k) (Fin k) K := A.updateCol j u
  let Bj : Matrix (Fin k) (Fin k) K := B₀.updateRow l₀ (fun i => if i = j then u l₀ else 0)
  have hEC_entry : ∀ l i : Fin k,
      (E * Cj) l i =
        if l = l₀ then (if i = j then u l₀ else A l₀ i)
        else (if i = j then 0 else A l i - (u l / u l₀) * A l₀ i) := by
    intro l i
    rw [Matrix.mul_apply]
    by_cases hl : l = l₀
    · rw [hl]
      have hsum : ∑ m : Fin k, E l₀ m * Cj m i = Cj l₀ i := by
        rw [Finset.sum_eq_single l₀]
        · simp [E]
        · intro m _ hm; simp [E, Ne.symm hm]
        · intro h; exact absurd (Finset.mem_univ l₀) h
      rw [hsum]
      by_cases hi : i = j
      · subst hi; simp [Cj, Matrix.updateCol_self]
      · simp [Cj, hi]
    · have hsum : ∑ m : Fin k, E l m * Cj m i = Cj l i - (u l / u l₀) * Cj l₀ i := by
        have hsplit : ∀ m : Fin k, E l m * Cj m i =
            (if l = m then Cj m i else 0) - (if m = l₀ then (u l / u l₀) * Cj m i else 0) := by
          intro m
          by_cases hlm : l = m <;> by_cases hml0 : m = l₀
          · exact absurd (hlm.trans hml0) hl
          · simp [E, hlm, hml0]
          · simp [E, hl, hml0]
          · simp [E, hl, hlm, hml0]
        simp_rw [hsplit, Finset.sum_sub_distrib]
        simp
      rw [hsum]
      by_cases hi : i = j
      · subst hi
        simp only [hl, ↓reduceIte, Cj, Matrix.updateCol_self]
        field_simp [hu]
        ring
      · simp [hl, hi, Cj]
  -- Now compare `Bj.det` and `(E * Cj).det` term-by-term in `Matrix.det_apply`!
  have hdet_eq : Bj.det = (E * Cj).det := by
    rw [Matrix.det_apply, Matrix.det_apply]
    refine Finset.sum_congr rfl fun σ _ => ?_
    congr 1
    by_cases hσ : σ j = l₀
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [hEC_entry (σ i) i]
      by_cases hi : i = j
      · subst hi; simp [Bj, hσ, Matrix.updateRow_self]
      · have hσne : σ i ≠ l₀ := fun h => hi (σ.injective (h.trans hσ.symm))
        simp [Bj, B₀, hi, hσne]
    · -- Both products are 0!
      have h1 : ∏ i : Fin k, Bj (σ i) i = 0 := by
        have hi_ne : σ.symm l₀ ≠ j := fun h => hσ (by rw [← h, Equiv.apply_symm_apply])
        apply Finset.prod_eq_zero (Finset.mem_univ (σ.symm l₀))
        simp [Bj, Matrix.updateRow_self, hi_ne]
      have h2 : ∏ i : Fin k, (E * Cj) (σ i) i = 0 := by
        apply Finset.prod_eq_zero (Finset.mem_univ j)
        rw [hEC_entry (σ j) j]
        simp [hσ]
      rw [h1, h2]
  rw [show B₀.updateRow l₀ (fun i => if i = j then u l₀ else 0) = Bj from rfl,
    hdet_eq, Matrix.det_mul, hE_det, one_mul]

/- ## Section 2: HahnSeries Ring Homomorphism and Valuation Helpers -/

/-- Functorial ring homomorphism `HahnSeries ℝ F →+* HahnSeries ℝ F'` induced by `f : F →+* F'`. -/
noncomputable def mapRingHom {F F' : Type*} [Field F] [Field F'] (f : F →+* F') :
    HahnSeries ℝ F →+* HahnSeries ℝ F' where
  toFun x := x.map f
  map_zero' := by
    ext r
    simp [HahnSeries.map_coeff]
  map_one' := by
    ext r
    by_cases hr : r = 0
    · subst hr; simp [HahnSeries.map_coeff]
    · simp [HahnSeries.map_coeff, HahnSeries.coeff_one, hr]
  map_add' x y := HahnSeries.map_add f.toAddMonoidHom
  map_mul' x y := HahnSeries.map_mul f.toNonUnitalRingHom

@[simp]
lemma mapRingHom_coeff {F F' : Type*} [Field F] [Field F'] (f : F →+* F')
    (x : HahnSeries ℝ F) (r : ℝ) :
    (mapRingHom f x).coeff r = f (x.coeff r) := rfl

lemma mapRingHom_injective {F F' : Type*} [Field F] [Field F'] (f : F →+* F')
    (hf : Function.Injective f) :
    Function.Injective (mapRingHom f) := by
  intro x y hxy
  ext r
  apply hf
  exact congrArg (fun z : HahnSeries ℝ F' => z.coeff r) hxy

lemma addVal_mapRingHom {F F' : Type*} [Field F] [Field F'] (f : F →+* F')
    (hf : Function.Injective f) (x : HahnSeries ℝ F) :
    HahnSeries.addVal ℝ F' (mapRingHom f x) = HahnSeries.addVal ℝ F x := by
  rw [HahnSeries.addVal_apply, HahnSeries.addVal_apply]
  by_cases hx : x = 0
  · subst hx; simp
  · have hfx : mapRingHom f x ≠ 0 := by
      intro h
      exact hx (mapRingHom_injective f hf (by simpa using h))
    have hsupp : (mapRingHom f x).support = x.support := by
      ext r
      simp only [HahnSeries.mem_support, mapRingHom_coeff, ne_eq]
      exact ⟨fun h h0 => h (by rw [h0, map_zero]), fun h h0 => h (hf (by rw [h0, map_zero]))⟩
    rw [← HahnSeries.order_eq_orderTop_of_ne_zero hx,
      ← HahnSeries.order_eq_orderTop_of_ne_zero hfx, WithTop.coe_eq_coe]
    unfold HahnSeries.order
    simp only [dif_neg hx, dif_neg hfx]
    have hmem1 : x.isPWO_support.isWF.min (HahnSeries.support_nonempty_iff.mpr hx) ∈ (mapRingHom f x).support := by
      rw [hsupp]; exact Set.IsWF.min_mem _ _
    have hmem2 : (mapRingHom f x).isPWO_support.isWF.min (HahnSeries.support_nonempty_iff.mpr hfx) ∈ x.support := by
      rw [← hsupp]; exact Set.IsWF.min_mem _ _
    exact le_antisymm (Set.IsWF.min_le _ _ hmem1) (Set.IsWF.min_le _ _ hmem2)

lemma addVal_single_of_ne_zero {F : Type*} [Field F] {r : ℝ} {c : F} (hc : c ≠ 0) :
    HahnSeries.addVal ℝ F (HahnSeries.single r c) = (r : WithTop ℝ) := by
  rw [HahnSeries.addVal_apply, HahnSeries.orderTop_single hc]

lemma addVal_sum_ge {F ι : Type*} [Field F] (s : Finset ι) (f : ι → HahnSeries ℝ F)
    (a : WithTop ℝ) (h : ∀ i ∈ s, a ≤ HahnSeries.addVal ℝ F (f i)) :
    a ≤ HahnSeries.addVal ℝ F (∑ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    have h1 : a ≤ HahnSeries.addVal ℝ F (f i) := h i (Finset.mem_insert_self i s)
    have h2 : a ≤ HahnSeries.addVal ℝ F (∑ j ∈ s, f j) :=
      ih (fun j hj => h j (Finset.mem_insert_of_mem hj))
    exact (le_min h1 h2).trans ((HahnSeries.addVal ℝ F).map_add _ _)

lemma addVal_eq_of_ge_and_coeff_ne_zero {F : Type*} [Field F] {x : HahnSeries ℝ F} {r : ℝ}
    (hle : (r : WithTop ℝ) ≤ HahnSeries.addVal ℝ F x) (hc : x.coeff r ≠ 0) :
    HahnSeries.addVal ℝ F x = (r : WithTop ℝ) :=
  le_antisymm (HahnSeries.addVal_le_of_coeff_ne_zero hc) hle

/- ## Section 3: Multivariate Polynomial Non-Cancellation Lemmas -/

/-- Base-case non-cancellation: for independent variables `X (x, tag, l)` in `MvPolynomial`,
the coefficient of `t ^ m₀` in `det (HahnSeries.single (w l (X i)) (X (X i, i, l)))` is nonzero
whenever `m₀` is attained by some permutation `σ₀`. -/
theorem base_det_coeff_ne_zero {M : Type} {k : ℕ}
    (X : Fin k → M) (w : Fin k → M → ℝ) (m₀ : ℝ)
    (hmin : ∃ σ₀ : Equiv.Perm (Fin k), ∑ i : Fin k, w (σ₀ i) (X i) = m₀) :
    let F₀ := FractionRing (MvPolynomial (M × Fin k × Fin k) ℚ)
    let q₀ : M → Fin k → Fin k → HahnSeries ℝ F₀ :=
      fun x tag l => HahnSeries.single (w l x)
        (algebraMap (MvPolynomial (M × Fin k × Fin k) ℚ) F₀ (MvPolynomial.X (x, tag, l)))
    (Matrix.of (fun l i => q₀ (X i) i l)).det.coeff m₀ ≠ 0 := by
  classical
  intro F₀ q₀
  obtain ⟨σ₀, hσ₀⟩ := hmin
  let A : Matrix (Fin k) (Fin k) (HahnSeries ℝ F₀) := Matrix.of (fun l i => q₀ (X i) i l)
  -- Expand `A.det` as a sum of single-term Hahn series over `σ : Equiv.Perm (Fin k)`.
  have hprod : ∀ σ : Equiv.Perm (Fin k),
      ∏ i : Fin k, A (σ i) i =
        HahnSeries.single (∑ i : Fin k, w (σ i) (X i))
          (algebraMap (MvPolynomial (M × Fin k × Fin k) ℚ) F₀
            (∏ i : Fin k, MvPolynomial.X (X i, i, σ i))) := by
    intro σ
    -- Prove by `Finset.induction_on` on `Finset.univ`!
    have hgen : ∀ s : Finset (Fin k),
        ∏ i ∈ s, A (σ i) i =
          HahnSeries.single (∑ i ∈ s, w (σ i) (X i))
            (algebraMap (MvPolynomial (M × Fin k × Fin k) ℚ) F₀
              (∏ i ∈ s, MvPolynomial.X (X i, i, σ i))) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp [HahnSeries.single_zero_one]
      | insert i s hi ih =>
        rw [Finset.prod_insert hi, Finset.sum_insert hi, Finset.prod_insert hi, ih, map_mul]
        simp only [A, Matrix.of_apply, q₀]
        rw [HahnSeries.single_mul_single]
    exact hgen Finset.univ
  have hdet_coeff : A.det.coeff m₀ =
      algebraMap (MvPolynomial (M × Fin k × Fin k) ℚ) F₀
        (∑ σ : Equiv.Perm (Fin k),
          if ∑ i : Fin k, w (σ i) (X i) = m₀ then
            MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) * (∏ i : Fin k, MvPolynomial.X (X i, i, σ i))
          else 0) := by
    rw [Matrix.det_apply, HahnSeries.coeff_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun σ _ => ?_
    rw [hprod σ, Units.smul_def]
    have hsmul : ((Equiv.Perm.sign σ : ℤ) •
        HahnSeries.single (∑ i : Fin k, w (σ i) (X i))
          (algebraMap (MvPolynomial (M × Fin k × Fin k) ℚ) F₀
            (∏ i : Fin k, MvPolynomial.X (X i, i, σ i)))).coeff m₀ =
        (Equiv.Perm.sign σ : ℤ) •
          (HahnSeries.single (∑ i : Fin k, w (σ i) (X i))
            (algebraMap (MvPolynomial (M × Fin k × Fin k) ℚ) F₀
              (∏ i : Fin k, MvPolynomial.X (X i, i, σ i)))).coeff m₀ := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;> simp [hsign]
    rw [hsmul, HahnSeries.coeff_single]
    by_cases h : ∑ i : Fin k, w (σ i) (X i) = m₀
    · simp only [h, ↓reduceIte, map_mul, zsmul_eq_mul]
      have hc : (algebraMap (MvPolynomial (M × Fin k × Fin k) ℚ) F₀)
          (MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ)) = ((Equiv.Perm.sign σ : ℤ) : F₀) := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with hsign | hsign <;> simp [hsign]
      rw [hc]
    · simp only [h, Ne.symm h, ↓reduceIte, smul_zero, map_zero]
  rw [hdet_coeff]
  -- Show the polynomial `P` is nonzero by evaluating its coefficient at the monomial of `σ₀`!
  let P : MvPolynomial (M × Fin k × Fin k) ℚ :=
    ∑ σ : Equiv.Perm (Fin k),
      if ∑ i : Fin k, w (σ i) (X i) = m₀ then
        MvPolynomial.C ((Equiv.Perm.sign σ : ℤ) : ℚ) * (∏ i : Fin k, MvPolynomial.X (X i, i, σ i))
      else 0
  have hP_ne : P ≠ 0 := by
    let d₀ : (M × Fin k × Fin k) →₀ ℕ := ∑ i : Fin k, Finsupp.single (X i, i, σ₀ i) 1
    have hmon : ∀ σ : Equiv.Perm (Fin k),
        ∏ i : Fin k, (MvPolynomial.X (X i, i, σ i) : MvPolynomial (M × Fin k × Fin k) ℚ) =
          MvPolynomial.monomial (∑ i : Fin k, Finsupp.single (X i, i, σ i) 1) 1 := by
      intro σ
      have hgen : ∀ s : Finset (Fin k),
          ∏ i ∈ s, (MvPolynomial.X (X i, i, σ i) : MvPolynomial (M × Fin k × Fin k) ℚ) =
            MvPolynomial.monomial (∑ i ∈ s, Finsupp.single (X i, i, σ i) 1) 1 := by
        intro s
        induction s using Finset.induction_on with
        | empty => simp [MvPolynomial.monomial_zero']
        | insert i s hi ih =>
          rw [Finset.prod_insert hi, Finset.sum_insert hi, ih, MvPolynomial.X,
            MvPolynomial.monomial_mul, one_mul]
      exact hgen Finset.univ
    have hdeg_inj : ∀ σ : Equiv.Perm (Fin k),
        (∑ i : Fin k, Finsupp.single (X i, i, σ i) 1) = d₀ → σ = σ₀ := by
      intro σ heq
      refine Equiv.ext fun i => ?_
      have hval := congrArg (fun f : (M × Fin k × Fin k) →₀ ℕ => f (X i, i, σ i)) heq
      simp only [d₀, Finsupp.finsetSum_apply, Finsupp.single_apply] at hval
      have hlhs : (∑ j : Fin k, if (X j, j, σ j) = (X i, i, σ i) then (1 : ℕ) else 0) = 1 := by
        rw [Finset.sum_eq_single i]
        · simp
        · intro j _ hji
          have : (X j, j, σ j) ≠ (X i, i, σ i) := fun h => hji (congrArg (fun t => t.2.1) h)
          simp [this]
        · intro h; exact absurd (Finset.mem_univ i) h
      rw [hlhs] at hval
      by_contra hne
      have hrhs : (∑ j : Fin k, if (X j, j, σ₀ j) = (X i, i, σ i) then (1 : ℕ) else 0) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        by_cases hji : j = i
        · subst hji
          have : (X j, j, σ₀ j) ≠ (X j, j, σ j) := fun h => hne (congrArg (fun t => t.2.2) h).symm
          simp [this]
        · have : (X j, j, σ₀ j) ≠ (X i, i, σ i) := fun h => hji (congrArg (fun t => t.2.1) h)
          simp [this]
      omega
    have hcoeff : MvPolynomial.coeff d₀ P = ((Equiv.Perm.sign σ₀ : ℤ) : ℚ) := by
      simp only [P, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single σ₀]
      · simp only [hσ₀, ↓reduceIte, hmon σ₀, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
          d₀, ↓reduceIte, mul_one]
      · intro σ _ hσ
        split_ifs with h
        · rw [hmon σ, MvPolynomial.coeff_C_mul, MvPolynomial.coeff_monomial,
            if_neg (fun heq => hσ (hdeg_inj σ heq)), mul_zero]
        · simp
      · intro h; exact absurd (Finset.mem_univ σ₀) h
    intro hP0
    rw [hP0, MvPolynomial.coeff_zero] at hcoeff
    have hsign : ((Equiv.Perm.sign σ₀ : ℤ) : ℚ) ≠ 0 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ₀) with h | h <;> simp [h]
    exact hsign hcoeff.symm
  intro h0
  change algebraMap (MvPolynomial (M × Fin k × Fin k) ℚ) F₀ P = 0 at h0
  exact hP_ne (IsFractionRing.injective (MvPolynomial (M × Fin k × Fin k) ℚ) F₀ (by simpa using h0))

/-- Inductive-step non-cancellation: for fresh indeterminates `a_{x, j}` and `b_s` over `F`,
the coefficient of `t ^ m` in `∑ j, ∑ s, a_{X j, j} * b_s * t^{d j} * ι(D j s)` is nonzero
whenever some `j₀` attains `d j₀ + addVal (D j₀ j₀) = m`. -/
theorem step_sum_coeff_ne_zero {M F : Type} [Field F] {k : ℕ}
    (X : Fin k → M) (dist_fn : M → ℝ) (D : Fin k → Fin k → HahnSeries ℝ F) (m : ℝ)
    (hmin : ∃ j₀ : Fin k, (dist_fn (X j₀) : WithTop ℝ) + HahnSeries.addVal ℝ F (D j₀ j₀) = (m : WithTop ℝ)) :
    let I := (M × Fin k) ⊕ Fin k
    let F' := FractionRing (MvPolynomial I F)
    let ι : F →+* F' := (algebraMap (MvPolynomial I F) F').comp MvPolynomial.C
    (∑ j : Fin k, ∑ s : Fin k,
      HahnSeries.single (dist_fn (X j))
        (algebraMap (MvPolynomial I F) F'
          (MvPolynomial.X (Sum.inl (X j, j)) * MvPolynomial.X (Sum.inr s))) *
      mapRingHom ι (D j s)).coeff m ≠ 0 := by
  classical
  intro I F' ι
  obtain ⟨j₀, hj₀⟩ := hmin
  -- Extract that `(D j₀ j₀).coeff (m - dist_fn (X j₀)) ≠ 0`.
  have hD_ne : D j₀ j₀ ≠ 0 := by
    intro h0
    rw [h0, (HahnSeries.addVal ℝ F).map_zero, add_top] at hj₀
    exact WithTop.top_ne_coe hj₀
  have hord : (D j₀ j₀).order = m - dist_fn (X j₀) := by
    rw [HahnSeries.addVal_apply_of_ne hD_ne, ← WithTop.coe_add, WithTop.coe_eq_coe] at hj₀
    linarith
  have hlead_ne : (D j₀ j₀).coeff (m - dist_fn (X j₀)) ≠ 0 := by
    rw [← hord, ← HahnSeries.leadingCoeff_eq]
    exact HahnSeries.leadingCoeff_ne_zero.mpr hD_ne
  -- Compute the `m`-th coefficient of the double sum as `algebraMap _ F' P`.
  let P : MvPolynomial I F :=
    ∑ j : Fin k, ∑ s : Fin k,
      MvPolynomial.C ((D j s).coeff (m - dist_fn (X j))) *
        (MvPolynomial.X (Sum.inl (X j, j)) * MvPolynomial.X (Sum.inr s))
  have hcoeff_eq :
      (∑ j : Fin k, ∑ s : Fin k,
        HahnSeries.single (dist_fn (X j))
          (algebraMap (MvPolynomial I F) F'
            (MvPolynomial.X (Sum.inl (X j, j)) * MvPolynomial.X (Sum.inr s))) *
        mapRingHom ι (D j s)).coeff m =
      algebraMap (MvPolynomial I F) F' P := by
    simp only [HahnSeries.coeff_sum, P, map_sum]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun s _ => ?_
    rw [HahnSeries.coeff_single_mul, mapRingHom_coeff]
    simp only [ι, RingHom.comp_apply, map_mul]
    ring
  rw [hcoeff_eq]
  have hP_ne : P ≠ 0 := by
    let d₀ : I →₀ ℕ := Finsupp.single (Sum.inl (X j₀, j₀)) 1 + Finsupp.single (Sum.inr j₀) 1
    have hmon : ∀ (j s : Fin k) (c : F),
        MvPolynomial.C c * (MvPolynomial.X (Sum.inl (X j, j)) * MvPolynomial.X (Sum.inr s) : MvPolynomial I F) =
          MvPolynomial.monomial (Finsupp.single (Sum.inl (X j, j)) 1 + Finsupp.single (Sum.inr s) 1) c := by
      intro j s c
      rw [MvPolynomial.X, MvPolynomial.X, MvPolynomial.monomial_mul, one_mul,
        MvPolynomial.C_mul_monomial, mul_one]
    have hdeg_inj : ∀ j s : Fin k,
        Finsupp.single (Sum.inl (X j, j)) 1 + Finsupp.single (Sum.inr s) 1 = d₀ →
        j = j₀ ∧ s = j₀ := by
      intro j s heq
      have hs : s = j₀ := by
        have h := congrArg (fun f : I →₀ ℕ => f (Sum.inr s)) heq
        simp only [d₀, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add] at h
        by_contra hne
        have hne' : (Sum.inr j₀ : I) ≠ Sum.inr s := fun he => hne (Sum.inr.inj he).symm
        simp [hne'] at h
      have hj : j = j₀ := by
        have h := congrArg (fun f : I →₀ ℕ => f (Sum.inl (X j, j))) heq
        simp only [d₀, Finsupp.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte, add_zero] at h
        by_contra hne
        have hne' : (Sum.inl (X j₀, j₀) : I) ≠ Sum.inl (X j, j) :=
          fun he => hne (congrArg Prod.snd (Sum.inl.inj he)).symm
        simp [hne'] at h
      exact ⟨hj, hs⟩
    have hP_coeff : MvPolynomial.coeff d₀ P = (D j₀ j₀).coeff (m - dist_fn (X j₀)) := by
      simp only [P, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single j₀]
      · rw [Finset.sum_eq_single j₀]
        · rw [hmon, MvPolynomial.coeff_monomial, if_pos rfl]
        · intro s _ hs
          rw [hmon, MvPolynomial.coeff_monomial, if_neg (fun heq => hs (hdeg_inj j₀ s heq).2)]
        · intro h; exact absurd (Finset.mem_univ j₀) h
      · intro j _ hj
        apply Finset.sum_eq_zero
        intro s _
        rw [hmon, MvPolynomial.coeff_monomial, if_neg (fun heq => hj (hdeg_inj j s heq).1)]
      · intro h; exact absurd (Finset.mem_univ j₀) h
    intro hP0
    rw [hP0, MvPolynomial.coeff_zero] at hP_coeff
    exact hlead_ne hP_coeff.symm
  intro h0
  exact hP_ne (IsFractionRing.injective (MvPolynomial I F) F' (by simpa using h0))

end KServerDetUpdate

namespace KServerMain

open KServerDetUpdate

lemma exists_nonzero_lincomb {K : Type*} [Field K] {k : ℕ} [NeZero k]
    (M : Matrix (Fin k) (Fin k) K) (hM : M.det ≠ 0) (c : Fin k → K)
    (hc : ∃ s, c s ≠ 0) :
    ∃ l₀ : Fin k, (∑ s : Fin k, c s * M l₀ s) ≠ 0 := by
  by_contra hall
  push Not at hall
  have hmv : M.mulVec c = 0 := by
    ext l
    simp only [Matrix.mulVec, dotProduct, Pi.zero_apply]
    simpa [mul_comm] using hall l
  have h1 : (M.adjugate * M).mulVec c = 0 := by
    rw [← Matrix.mulVec_mulVec, hmv, Matrix.mulVec_zero]
  rw [Matrix.adjugate_mul, Matrix.smul_mulVec, Matrix.one_mulVec] at h1
  obtain ⟨s₀, hs₀⟩ := hc
  have h2 := congrFun h1 s₀
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h2
  exact mul_ne_zero hM hs₀ h2

theorem kserver_determinantal_rep
    (M : Type) [Fintype M] [MetricSpace M] (k : ℕ) [NeZero k] (initial : Fin k → M)
    (W : List M → (Fin k → M) → ℝ)
    (hbase : ∀ X, W [] X = Finset.univ.inf' Finset.univ_nonempty
      (fun σ : Equiv.Perm (Fin k) => ∑ i, dist (initial i) (X (σ i))))
    (hstep : ∀ h r X, W (h ++ [r]) X = Finset.univ.inf' Finset.univ_nonempty
      (fun i => W h (Function.update X i r) + dist (X i) r)) :
    ∀ h : List M, ∃ (F : Type) (_ : Field F) (q : M → Fin k → Fin k → HahnSeries ℝ F),
      (∀ X, HahnSeries.addVal ℝ F (Matrix.of (fun l i => q (X i) i l)).det = (W h X : WithTop ℝ)) ∧
      ∀ X (tag : Fin k → Fin k), (W h X : WithTop ℝ) ≤
        HahnSeries.addVal ℝ F (Matrix.of (fun l i => q (X i) (tag i) l)).det := by
  classical
  intro h
  induction h using List.reverseRecOn with
  | nil =>
    let I₀ := M × Fin k × Fin k
    let F₀ := FractionRing (MvPolynomial I₀ ℚ)
    let q₀ : M → Fin k → Fin k → HahnSeries ℝ F₀ :=
      fun x tag l => HahnSeries.single (dist (initial l) x)
        (algebraMap (MvPolynomial I₀ ℚ) F₀ (MvPolynomial.X (x, tag, l)))
    have hge : ∀ X (tag : Fin k → Fin k), (W [] X : WithTop ℝ) ≤
        HahnSeries.addVal ℝ F₀ (Matrix.of (fun l i => q₀ (X i) (tag i) l)).det := by
      intro X tag
      rw [Matrix.det_apply]
      refine addVal_sum_ge Finset.univ _ (W [] X : WithTop ℝ) fun σ _ => ?_
      have hterm_ge : (W [] X : WithTop ℝ) ≤
          HahnSeries.addVal ℝ F₀ (∏ i : Fin k, q₀ (X i) (tag i) (σ i)) := by
        have hsum_ge : W [] X ≤ ∑ i : Fin k, dist (initial (σ i)) (X i) := by
          rw [hbase X]
          have hrew : ∑ i : Fin k, dist (initial (σ i)) (X i) =
              ∑ j : Fin k, dist (initial j) (X (σ⁻¹ j)) := by
            refine (Finset.sum_congr rfl fun i _ => ?_).trans
              (Equiv.sum_comp σ (fun j => dist (initial j) (X (σ⁻¹ j))))
            simp
          rw [hrew]
          exact Finset.inf'_le (fun τ : Equiv.Perm (Fin k) => ∑ i, dist (initial i) (X (τ i)))
            (Finset.mem_univ σ⁻¹)
        have hprod_val : HahnSeries.addVal ℝ F₀ (∏ i : Fin k, q₀ (X i) (tag i) (σ i)) =
            ((∑ i : Fin k, dist (initial (σ i)) (X i) : ℝ) : WithTop ℝ) := by
          have hprod_eq : ∀ s : Finset (Fin k),
              HahnSeries.addVal ℝ F₀ (∏ i ∈ s, q₀ (X i) (tag i) (σ i)) =
                ((∑ i ∈ s, dist (initial (σ i)) (X i) : ℝ) : WithTop ℝ) := by
            intro s
            induction s using Finset.induction_on with
            | empty => simp
            | insert i s hi ih =>
              rw [Finset.prod_insert hi, (HahnSeries.addVal ℝ F₀).map_mul, ih]
              have hne : algebraMap (MvPolynomial I₀ ℚ) F₀ (MvPolynomial.X (X i, tag i, σ i)) ≠ 0 := by
                intro h0
                have hX0 : (MvPolynomial.X (X i, tag i, σ i) : MvPolynomial I₀ ℚ) = 0 :=
                  IsFractionRing.injective (MvPolynomial I₀ ℚ) F₀ (by rw [map_zero]; exact h0)
                exact MvPolynomial.X_ne_zero _ hX0
              rw [addVal_single_of_ne_zero hne, ← WithTop.coe_add, Finset.sum_insert hi]
          exact hprod_eq Finset.univ
        rw [hprod_val]
        exact WithTop.coe_le_coe.mpr hsum_ge
      simp only [Matrix.of_apply]
      have hsign : (Equiv.Perm.sign σ : ℤ) • (∏ i : Fin k, q₀ (X i) (tag i) (σ i)) =
          ((Equiv.Perm.sign σ : ℤ) : HahnSeries ℝ F₀) * (∏ i : Fin k, q₀ (X i) (tag i) (σ i)) := by
        rw [zsmul_eq_mul]
      rw [Units.smul_def, hsign, (HahnSeries.addVal ℝ F₀).map_mul]
      have hsign_val : HahnSeries.addVal ℝ F₀ ((Equiv.Perm.sign σ : ℤ) : HahnSeries ℝ F₀) = 0 := by
        rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h1 | h1 <;>
          simp [h1]
      rw [hsign_val, zero_add]
      exact hterm_ge
    refine ⟨F₀, inferInstance, q₀, ?_, hge⟩
    intro X
    refine addVal_eq_of_ge_and_coeff_ne_zero (hge X id) ?_
    have hmin : ∃ σ₀ : Equiv.Perm (Fin k), ∑ i : Fin k, dist (initial (σ₀ i)) (X i) = W [] X := by
      rw [hbase X]
      obtain ⟨τ, _, hτ⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun τ : Equiv.Perm (Fin k) => ∑ i, dist (initial i) (X (τ i)))
      refine ⟨τ⁻¹, ?_⟩
      have hrew : ∑ i : Fin k, dist (initial (τ⁻¹ i)) (X i) =
          ∑ j : Fin k, dist (initial j) (X (τ j)) := by
        refine (Finset.sum_congr rfl fun i _ => ?_).trans
          (Equiv.sum_comp τ⁻¹ (fun j => dist (initial j) (X (τ j))))
        simp
      rw [hrew, ← hτ]
    exact base_det_coeff_ne_zero X (fun l x => dist (initial l) x) (W [] X) hmin
  | append_singleton h r ih =>
    obtain ⟨F, hF, q, hEq, hGe⟩ := ih
    let I := (M × Fin k) ⊕ Fin k
    let P := MvPolynomial I F
    let F' := FractionRing P
    let ι : F →+* F' := (algebraMap P F').comp MvPolynomial.C
    have hι_inj : Function.Injective ι :=
      (IsFractionRing.injective P F').comp (MvPolynomial.C_injective I F)
    let a : M → Fin k → F' := fun x tag => algebraMap P F' (MvPolynomial.X (Sum.inl (x, tag)))
    let b : Fin k → F' := fun s => algebraMap P F' (MvPolynomial.X (Sum.inr s))
    have ha_ne : ∀ x tag, a x tag ≠ 0 := by
      intro x tag h0
      exact MvPolynomial.X_ne_zero _ (IsFractionRing.injective P F' (by simpa [a] using h0))
    have hb_ne : ∀ s, b s ≠ 0 := by
      intro s h0
      exact MvPolynomial.X_ne_zero _ (IsFractionRing.injective P F' (by simpa [b] using h0))
    let q_lift : M → Fin k → Fin k → HahnSeries ℝ F' := fun x tag l => mapRingHom ι (q x tag l)
    let u : Fin k → HahnSeries ℝ F' := fun l => ∑ s : Fin k, HahnSeries.single 0 (b s) * q_lift r s l
    have hu_exists : ∃ l₀ : Fin k, u l₀ ≠ 0 := by
      let Mr : Matrix (Fin k) (Fin k) (HahnSeries ℝ F) := Matrix.of (fun l s => q r s l)
      have hMr_det_ne : Mr.det ≠ 0 := by
        intro h0
        have hval := hEq (fun _ => r)
        change HahnSeries.addVal ℝ F Mr.det = (W h (fun _ => r) : WithTop ℝ) at hval
        rw [h0, (HahnSeries.addVal ℝ F).map_zero] at hval
        exact WithTop.top_ne_coe hval
      have hMrl_det_ne : (Mr.map (mapRingHom ι)).det ≠ 0 := by
        change ((mapRingHom ι).mapMatrix Mr).det ≠ 0
        rw [← RingHom.map_det]
        intro h0
        exact hMr_det_ne (mapRingHom_injective ι hι_inj (by rw [map_zero]; exact h0))
      have hc : ∃ s : Fin k, HahnSeries.single (0 : ℝ) (b s) ≠ 0 := by
        refine ⟨⟨0, NeZero.pos k⟩, ?_⟩
        intro h0
        have := congrArg (fun z : HahnSeries ℝ F' => z.coeff 0) h0
        simp [hb_ne] at this
      exact exists_nonzero_lincomb (Mr.map (mapRingHom ι)) hMrl_det_ne
        (fun s => HahnSeries.single 0 (b s)) hc
    obtain ⟨l₀, hl₀⟩ := hu_exists
    let q' : M → Fin k → Fin k → HahnSeries ℝ F' := fun x tag l =>
      if l = l₀ then u l₀ * HahnSeries.single (dist x r) (a x tag)
      else q_lift x tag l - (u l / u l₀) * q_lift x tag l₀
    have hdet_id : ∀ (X : Fin k → M) (tag : Fin k → Fin k),
        (Matrix.of (fun l i => q' (X i) (tag i) l)).det =
          ∑ j : Fin k, ∑ s : Fin k,
            HahnSeries.single (dist (X j) r)
              (algebraMap P F' (MvPolynomial.X (Sum.inl (X j, tag j)) * MvPolynomial.X (Sum.inr s))) *
            mapRingHom ι (Matrix.of (fun l i => q (Function.update X j r i) (Function.update tag j s i) l)).det := by
      intro X tag
      let A : Matrix (Fin k) (Fin k) (HahnSeries ℝ F') := Matrix.of (fun l i => q_lift (X i) (tag i) l)
      have h1 := det_row_update_eq_sum_updateCol l₀ A u hl₀
        (fun i => HahnSeries.single (dist (X i) r) (a (X i) (tag i)))
      change (Matrix.of (fun l i =>
        if l = l₀ then u l₀ * HahnSeries.single (dist (X i) r) (a (X i) (tag i))
        else A l i - (u l / u l₀) * A l₀ i)).det = _
      rw [h1]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hcol : (A.updateCol j u).det =
          ∑ s : Fin k, HahnSeries.single 0 (b s) *
            mapRingHom ι (Matrix.of (fun l i => q (Function.update X j r i) (Function.update tag j s i) l)).det := by
        have hcol_sum : ∀ (t : Finset (Fin k)) (v : Fin k → Fin k → HahnSeries ℝ F'),
            (A.updateCol j (∑ s ∈ t, v s)).det = ∑ s ∈ t, (A.updateCol j (v s)).det := by
          intro t v
          induction t using Finset.induction_on with
          | empty =>
            simp only [Finset.sum_empty]
            exact Matrix.det_eq_zero_of_column_eq_zero j (fun l => by simp [Matrix.updateCol_self])
          | insert s t hs ih =>
            rw [Finset.sum_insert hs, Matrix.det_updateCol_add, ih, Finset.sum_insert hs]
        have hu_fn : u = ∑ s : Fin k, (HahnSeries.single (0 : ℝ) (b s)) • (fun l => q_lift r s l) := by
          ext l
          simp [u, Finset.sum_apply, smul_eq_mul]
        rw [hu_fn, hcol_sum]
        refine Finset.sum_congr rfl fun s _ => ?_
        rw [Matrix.det_updateCol_smul]
        congr 1
        rw [RingHom.map_det]
        congr 1
        ext l i
        by_cases hij : i = j
        · subst hij; simp [A, q_lift, Matrix.updateCol_self]
        · simp [A, q_lift, hij]
      rw [hcol, Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [← mul_assoc, HahnSeries.single_mul_single, add_zero]
      simp only [a, b, map_mul]
    have hge' : ∀ X (tag : Fin k → Fin k), (W (h ++ [r]) X : WithTop ℝ) ≤
        HahnSeries.addVal ℝ F' (Matrix.of (fun l i => q' (X i) (tag i) l)).det := by
      intro X tag
      rw [hdet_id X tag]
      refine addVal_sum_ge Finset.univ _ _ fun j _ => ?_
      refine addVal_sum_ge Finset.univ _ _ fun s _ => ?_
      rw [(HahnSeries.addVal ℝ F').map_mul, addVal_mapRingHom ι hι_inj]
      have hprod_ne : algebraMap P F' (MvPolynomial.X (Sum.inl (X j, tag j)) * MvPolynomial.X (Sum.inr s)) ≠ 0 := by
        rw [map_mul]
        exact mul_ne_zero (ha_ne (X j) (tag j)) (hb_ne s)
      rw [addVal_single_of_ne_zero hprod_ne]
      have hih := hGe (Function.update X j r) (Function.update tag j s)
      have hle_step : W (h ++ [r]) X ≤ W h (Function.update X j r) + dist (X j) r := by
        rw [hstep h r X]
        exact Finset.inf'_le (fun i => W h (Function.update X i r) + dist (X i) r) (Finset.mem_univ j)
      calc (W (h ++ [r]) X : WithTop ℝ)
          ≤ ((W h (Function.update X j r) + dist (X j) r : ℝ) : WithTop ℝ) :=
            WithTop.coe_le_coe.mpr hle_step
        _ = (dist (X j) r : WithTop ℝ) + (W h (Function.update X j r) : WithTop ℝ) := by
            rw [WithTop.coe_add, add_comm]
        _ ≤ (dist (X j) r : WithTop ℝ) +
            HahnSeries.addVal ℝ F
              (Matrix.of (fun l i => q (Function.update X j r i) (Function.update tag j s i) l)).det := by
            gcongr
    refine ⟨F', inferInstance, q', ?_, hge'⟩
    intro X
    refine addVal_eq_of_ge_and_coeff_ne_zero (hge' X id) ?_
    have hdet_id' := hdet_id X id
    dsimp only [id] at hdet_id'
    rw [hdet_id']
    let D : Fin k → Fin k → HahnSeries ℝ F := fun j s =>
      (Matrix.of (fun l i => q (Function.update X j r i) (Function.update id j s i) l)).det
    have hmin : ∃ j₀ : Fin k,
        (dist (X j₀) r : WithTop ℝ) + HahnSeries.addVal ℝ F (D j₀ j₀) = (W (h ++ [r]) X : WithTop ℝ) := by
      rw [hstep h r X]
      obtain ⟨j₀, _, hj₀⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i => W h (Function.update X i r) + dist (X i) r)
      refine ⟨j₀, ?_⟩
      have hupd_id : Function.update (id : Fin k → Fin k) j₀ j₀ = id := Function.update_eq_self j₀ id
      have hD : HahnSeries.addVal ℝ F (D j₀ j₀) = (W h (Function.update X j₀ r) : WithTop ℝ) := by
        dsimp only [D]
        rw [hupd_id]
        exact hEq (Function.update X j₀ r)
      rw [hD, ← WithTop.coe_add, add_comm, ← hj₀]
    exact step_sum_coeff_ne_zero X (fun x => dist x r) D (W (h ++ [r]) X) hmin

end KServerMain

theorem OMA.solution : OMA.R_wpc_k_server_conjecture_R1.H1 := by
  intro M _ _ k _ initial W hbase hstep h
  obtain ⟨F, hF, q, hEq, hGe⟩ := KServerMain.kserver_determinantal_rep M k initial W hbase hstep h
  exact ⟨HahnSeries ℝ F, inferInstance, HahnSeries.addVal ℝ F, q, hEq, hGe⟩
