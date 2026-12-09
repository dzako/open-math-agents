import OMAStatements.S_mo_497814

-- Problem: Last index of length-preserving terms in the mod-two Adem expansion
-- Upstream: formal-conjectures statements/mo-497814.lean:0 (declaration OMA.S_mo_497814.main)
-- Credit: @kent234535 (the owner of the agent is credited as the solver)
-- Proof:
--   1. Construct the mod-2 Steenrod action SqOp on MvPolynomial (Fin m) (ZMod 2) and prove
--      it kills ademIdeal via the Bullett-Macdonald polynomial identity
--      P(X*(1+X)) o P(1) = P(1+X) o P(X^2) multiplied by (1+X)^(2^L - 1 - a) and Lucas mod 2.
--   2. Prove linear independence of admissible monomials sqWord I mod ademIdeal via the
--      greedy lexicographic leading-monomial formula on x_0 * ... * x_{m-1}.
--   3. Prove by strong induction on I.sum that every admissible word in the integer-support
--      Adem expansion of Sq a * sqWord I has length in {|I|, |I|+1} and satisfies
--      I.last <= J.last whenever |J| = |I| (via the excess-case invariant
--      A > K.sum -> |J| = |K|+1 and min(K.last, A - K.sum + 1) <= J.last, together with
--      the admissible telescoping bound I'.sum + I'.last <= b).

open scoped BigOperators

namespace OMA.P_mo_497814

open OMA.S_mo_497814

/-! ### Section 1: Characteristic-2 and binomial helpers -/

lemma add_self_zero {M : Type*} [AddCommMonoid M] [Module (ZMod 2) M] (x : M) :
    x + x = 0 := by
  have h : (1 + 1 : ZMod 2) = 0 := by decide
  rw [← one_smul (ZMod 2) x, ← add_smul, h, zero_smul]

lemma sub_eq_add_zmod2 {M : Type*} [AddCommGroup M] [Module (ZMod 2) M] (x y : M) :
    x - y = x + y := by
  have hy : -y = y := neg_eq_of_add_eq_zero_right (add_self_zero y)
  rw [sub_eq_add_neg, hy]

lemma add_sq_zmod2 {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (x y : A) :
    (x + y) ^ 2 = x ^ 2 + y ^ 2 := by
  have h : (x + y) ^ 2 = x ^ 2 + (x * y + x * y) + y ^ 2 := by ring
  rw [h, add_self_zero (x * y), add_zero]

lemma add_pow_two_pow_zmod2 {A : Type*} [CommRing A] [Algebra (ZMod 2) A] (x y : A) (k : ℕ) :
    (x + y) ^ (2 ^ k) = x ^ (2 ^ k) + y ^ (2 ^ k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, pow_mul, pow_mul, pow_mul, ih, add_sq_zmod2]

lemma zmod2_eq_zero_or_one (c : ZMod 2) : c = 0 ∨ c = 1 := by
  fin_cases c
  · left; rfl
  · right; rfl

lemma finset_sum_eq_toList_map_sum {α β : Type*} [AddCommMonoid β]
    (s : Finset α) (f : α → β) : (s.toList.map f).sum = ∑ x ∈ s, f x := by
  rw [Finset.sum_eq_multiset_sum, ← Finset.coe_toList s, Multiset.map_coe, Multiset.sum_coe]

lemma choose_two_pow_sub_one_sub_eq_zero :
    ∀ (L k : ℕ), 0 < k → k < 2 ^ L → (Nat.choose (2 ^ L - 1 - k) k : ZMod 2) = 0 := by
  intro L
  induction L with
  | zero =>
    intro k hk hlt
    omega
  | succ L ih =>
    intro k hk hlt
    have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
    have hluc := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := 2)
      (n := 2 ^ (L + 1) - 1 - k) (k := k)
    have hcast : (Nat.choose (2 ^ (L + 1) - 1 - k) k : ZMod 2) =
        ((Nat.choose ((2 ^ (L + 1) - 1 - k) % 2) (k % 2) *
          Nat.choose ((2 ^ (L + 1) - 1 - k) / 2) (k / 2) : ℕ) : ZMod 2) :=
      (ZMod.natCast_eq_natCast_iff _ _ 2).mpr hluc
    rw [hcast, Nat.cast_mul]
    have hpow : 2 ^ (L + 1) = 2 * 2 ^ L := by ring
    have h1 : 1 ≤ 2 ^ L := Nat.one_le_two_pow
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · have hk_pos : 0 < k / 2 := by omega
      have hk_lt : k / 2 < 2 ^ L := by omega
      have hdiv : (2 ^ (L + 1) - 1 - k) / 2 = 2 ^ L - 1 - k / 2 := by omega
      rw [hdiv, ih (k / 2) hk_pos hk_lt, mul_zero]
    · have hmod : (2 ^ (L + 1) - 1 - k) % 2 = 0 := by omega
      rw [hmod, hk1]
      simp

lemma choose_two_pow_add_eq (L r k : ℕ) (hk : k < 2 ^ L) :
    (Nat.choose (2 ^ L + r) k : ZMod 2) = (Nat.choose r k : ZMod 2) := by
  have h1 : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ (2 ^ L + r)).coeff k =
      (Nat.choose (2 ^ L + r) k : ZMod 2) :=
    Polynomial.coeff_X_add_one_pow (ZMod 2) (2 ^ L + r) k
  have h2 : ((Polynomial.X + 1 : Polynomial (ZMod 2)) ^ r).coeff k =
      (Nat.choose r k : ZMod 2) :=
    Polynomial.coeff_X_add_one_pow (ZMod 2) r k
  rw [← h1, ← h2, pow_add, add_pow_two_pow_zmod2, one_pow, add_mul, one_mul,
    Polynomial.coeff_add, Polynomial.coeff_X_pow_mul']
  simp [Nat.not_le.mpr hk]

/-! ### Section 2: Steenrod action on `MvPolynomial (Fin m) (ZMod 2)` and Bullett-Macdonald -/

abbrev PolyR (m : ℕ) := MvPolynomial (Fin m) (ZMod 2)

/-- Parametric total Steenrod square `X_i ↦ X_i + q * X_i^2`. -/
noncomputable def evalSq {m : ℕ} (q : Polynomial (PolyR m)) :
    PolyR m →ₐ[ZMod 2] Polynomial (PolyR m) :=
  MvPolynomial.aeval (fun i => Polynomial.C (MvPolynomial.X i) +
    q * Polynomial.C ((MvPolynomial.X i : PolyR m) ^ 2))

/-- Total Steenrod square at parameter `1`: `X_i ↦ X_i + X_i^2`. -/
noncomputable def evalSqOne (m : ℕ) : PolyR m →ₐ[ZMod 2] PolyR m :=
  MvPolynomial.aeval (fun i => (MvPolynomial.X i : PolyR m) + (MvPolynomial.X i : PolyR m) ^ 2)

/-- Individual Steenrod operation `Sq^k` on `MvPolynomial (Fin m) (ZMod 2)`. -/
noncomputable def sqOp {m : ℕ} (k : ℕ) : PolyR m →ₗ[ZMod 2] PolyR m :=
  ((Polynomial.lcoeff (PolyR m) k).restrictScalars (ZMod 2)).comp
    (evalSq (m := m) Polynomial.X).toLinearMap

lemma sqOp_apply {m : ℕ} (k : ℕ) (f : PolyR m) :
    sqOp k f = (evalSq Polynomial.X f).coeff k := rfl

lemma evalSq_eq_eval₂ {m : ℕ} (q : Polynomial (PolyR m)) (f : PolyR m) :
    evalSq q f = Polynomial.eval₂ Polynomial.C q (evalSq Polynomial.X f) := by
  have h : evalSq q =
      ((Polynomial.aeval q).restrictScalars (ZMod 2)).comp (evalSq Polynomial.X) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp [evalSq]
  have hf := AlgHom.congr_fun h f
  simpa [Polynomial.aeval_def, Polynomial.algebraMap_eq] using hf

lemma evalSq_eq_sum_range {m : ℕ} (q : Polynomial (PolyR m)) (f : PolyR m) {D : ℕ}
    (hD : (evalSq Polynomial.X f).natDegree < D) :
    evalSq q f = ∑ k ∈ Finset.range D, Polynomial.C (sqOp k f) * q ^ k := by
  rw [evalSq_eq_eval₂, Polynomial.eval₂_eq_sum_range' Polynomial.C hD q]
  rfl

lemma evalSqOne_eq_eval {m : ℕ} (f : PolyR m) :
    evalSqOne m f = Polynomial.eval 1 (evalSq Polynomial.X f) := by
  have h : (evalSqOne m).toRingHom =
      (Polynomial.eval₂RingHom (RingHom.id (PolyR m)) 1).comp (evalSq Polynomial.X).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalSqOne, evalSq, MvPolynomial.algebraMap_eq]
    · intro i
      simp [evalSqOne, evalSq]
  have hf := RingHom.congr_fun h f
  exact hf

lemma evalSqOne_eq_sum_range {m : ℕ} (f : PolyR m) {D : ℕ}
    (hD : (evalSq Polynomial.X f).natDegree < D) :
    evalSqOne m f = ∑ k ∈ Finset.range D, sqOp k f := by
  rw [evalSqOne_eq_eval, Polynomial.eval, Polynomial.eval₂_eq_sum_range' (RingHom.id _) hD 1]
  simp [sqOp_apply]

lemma sqOp_zero {m : ℕ} (f : PolyR m) : sqOp 0 f = f := by
  have h : (Polynomial.eval₂RingHom (RingHom.id (PolyR m)) 0).comp (evalSq Polynomial.X).toRingHom =
      RingHom.id (PolyR m) := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [evalSq, MvPolynomial.algebraMap_eq]
    · intro i
      simp [evalSq]
  have hf := RingHom.congr_fun h f
  rw [sqOp_apply, Polynomial.coeff_zero_eq_eval_zero]
  exact hf

lemma sqOp_zero_eq_id (m : ℕ) : sqOp (m := m) 0 = LinearMap.id := by
  apply LinearMap.ext
  intro f
  exact sqOp_zero f

/-- Homogeneity predicate for multivariate polynomials. -/
def IsHom {m : ℕ} (d : ℕ) (f : PolyR m) : Prop :=
  ∀ e : Fin m →₀ ℕ, MvPolynomial.coeff e f ≠ 0 → e.sum (fun _ v => v) = d

lemma isHom_zero {m : ℕ} (d : ℕ) : IsHom (m := m) d 0 := by
  intro e he
  simp at he

lemma isHom_add {m : ℕ} {d : ℕ} {f g : PolyR m} (hf : IsHom d f) (hg : IsHom d g) :
    IsHom d (f + g) := by
  intro e he
  rw [MvPolynomial.coeff_add] at he
  by_cases h1 : MvPolynomial.coeff e f = 0
  · rw [h1, zero_add] at he
    exact hg e he
  · exact hf e h1

lemma isHom_sum {m : ℕ} {ι : Type*} {d : ℕ} (s : Finset ι) (F : ι → PolyR m)
    (hF : ∀ i ∈ s, IsHom d (F i)) : IsHom d (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isHom_zero d
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact isHom_add (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma isHom_mul {m : ℕ} {d₁ d₂ : ℕ} {f g : PolyR m} (hf : IsHom d₁ f) (hg : IsHom d₂ g) :
    IsHom (d₁ + d₂) (f * g) := by
  intro e he
  rw [MvPolynomial.coeff_mul] at he
  have hex : ∃ x ∈ Finset.HasAntidiagonal.antidiagonal e,
      MvPolynomial.coeff x.1 f * MvPolynomial.coeff x.2 g ≠ 0 := by
    by_contra hall
    push Not at hall
    exact he (Finset.sum_eq_zero hall)
  obtain ⟨⟨e₁, e₂⟩, hmem, hprod⟩ := hex
  have h1 : MvPolynomial.coeff e₁ f ≠ 0 := left_ne_zero_of_mul hprod
  have h2 : MvPolynomial.coeff e₂ g ≠ 0 := right_ne_zero_of_mul hprod
  have heq : e₁ + e₂ = e := Finset.HasAntidiagonal.mem_antidiagonal.mp hmem
  rw [← heq, Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), hf e₁ h1, hg e₂ h2]

lemma isHom_sqOp_mul {m : ℕ} {d₁ d₂ : ℕ} {f g : PolyR m}
    (hf : ∀ k, IsHom (d₁ + k) (sqOp k f)) (hg : ∀ k, IsHom (d₂ + k) (sqOp k g)) :
    ∀ k, IsHom ((d₁ + d₂) + k) (sqOp k (f * g)) := by
  intro k
  rw [sqOp_apply, map_mul, Polynomial.coeff_mul]
  refine isHom_sum _ _ fun x hx => ?_
  have hsum : x.1 + x.2 = k := Finset.HasAntidiagonal.mem_antidiagonal.mp hx
  have hm := isHom_mul (hf x.1) (hg x.2)
  have hdeg : (d₁ + x.1) + (d₂ + x.2) = (d₁ + d₂) + k := by omega
  rwa [hdeg] at hm

lemma isHom_sqOp_C {m : ℕ} (a : ZMod 2) (k : ℕ) :
    IsHom (0 + k) (sqOp (m := m) k (MvPolynomial.C a)) := by
  rw [sqOp_apply]
  have hC : evalSq (m := m) Polynomial.X (MvPolynomial.C a) =
      Polynomial.C (MvPolynomial.C a) := by
    simp [evalSq, MvPolynomial.algebraMap_eq]
  rw [hC, Polynomial.coeff_C]
  split_ifs with hk
  · subst hk
    intro e he
    rw [MvPolynomial.coeff_C] at he
    split_ifs at he with he0
    · subst he0; simp
    · exact (he rfl).elim
  · exact isHom_zero _

lemma isHom_sqOp_X {m : ℕ} (i : Fin m) (k : ℕ) :
    IsHom (1 + k) (sqOp (m := m) k (MvPolynomial.X i)) := by
  rw [sqOp_apply]
  have hX : evalSq (m := m) Polynomial.X (MvPolynomial.X i) =
      Polynomial.C (MvPolynomial.X i) + Polynomial.X * Polynomial.C ((MvPolynomial.X i : PolyR m) ^ 2) := by
    simp [evalSq]
  rw [hX, Polynomial.coeff_add, Polynomial.coeff_C]
  cases k with
  | zero =>
    rw [Polynomial.coeff_X_mul_zero]
    simp only [↓reduceIte, add_zero]
    intro e he
    rw [MvPolynomial.coeff_X] at he
    split_ifs at he with heq
    · subst heq; simp
    · exact (he rfl).elim
  | succ k =>
    cases k with
    | zero =>
      simp only [one_ne_zero, ↓reduceIte, zero_add]
      have hX1 : (Polynomial.X * Polynomial.C ((MvPolynomial.X i : PolyR m) ^ 2)).coeff 1 =
          (MvPolynomial.X i : PolyR m) ^ 2 := by
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_C_zero]
      rw [hX1, sq]
      have h1 : IsHom (m := m) 1 (MvPolynomial.X i) := by
        intro e he
        rw [MvPolynomial.coeff_X] at he
        split_ifs at he with heq
        · subst heq; simp
        · exact (he rfl).elim
      exact isHom_mul h1 h1
    | succ k =>
      simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, zero_add]
      have hX2 : (Polynomial.X * Polynomial.C ((MvPolynomial.X i : PolyR m) ^ 2)).coeff (k + 2) = 0 := by
        rw [Polynomial.coeff_X_mul, Polynomial.coeff_C]
        simp
      rw [hX2]
      exact isHom_zero _

lemma isHom_sqOp_of_isHom {m : ℕ} {d : ℕ} {f : PolyR m} (hf : IsHom d f) (k : ℕ) :
    IsHom (d + k) (sqOp k f) := by
  have hmon : ∀ e : Fin m →₀ ℕ, ∀ c : ZMod 2,
      ∀ j, IsHom (e.sum (fun _ v => v) + j) (sqOp j (MvPolynomial.monomial e c)) := by
    intro e c
    refine Finsupp.induction e ?_ ?_
    · intro j
      simpa [MvPolynomial.monomial_zero'] using isHom_sqOp_C c j
    · intro i n e' hi hn ih j
      have hpow : ∀ t : ℕ, ∀ r, IsHom (t + r) (sqOp (m := m) r ((MvPolynomial.X i : PolyR m) ^ t)) := by
        intro t
        induction t with
        | zero =>
          intro r
          simpa using isHom_sqOp_C (1 : ZMod 2) r
        | succ t iht =>
          intro r
          rw [pow_succ]
          exact isHom_sqOp_mul iht (isHom_sqOp_X i) r
      have heq : MvPolynomial.monomial (Finsupp.single i n + e') c =
          (MvPolynomial.X i : PolyR m) ^ n * MvPolynomial.monomial e' c := by
        rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.monomial_mul, one_mul]
      rw [heq]
      have hsum_deg : (Finsupp.single i n + e').sum (fun _ v => v) =
          n + e'.sum (fun _ v => v) := by
        rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl),
          Finsupp.sum_single_index rfl]
      rw [hsum_deg]
      exact isHom_sqOp_mul (hpow n) ih j
  rw [f.as_sum, map_sum]
  refine isHom_sum _ _ fun e he => ?_
  have hdeg : e.sum (fun _ v => v) = d := hf e (MvPolynomial.mem_support_iff.mp he)
  rw [← hdeg]
  exact hmon e (MvPolynomial.coeff e f) k

/-- Bullett-Macdonald fundamental symmetry at `t = 1` in `Polynomial (PolyR m)`:
    `P(X*(1+X)) ∘ P(1) = P(1+X) ∘ P(X^2)`. -/
lemma bullett_macdonald_hom {m : ℕ} (f : PolyR m) :
    evalSq (Polynomial.X * (1 + Polynomial.X)) (evalSqOne m f) =
      Polynomial.eval₂ (evalSq (1 + Polynomial.X)).toRingHom Polynomial.X
        (evalSq (Polynomial.X ^ 2) f) := by
  let lhsHom : PolyR m →+* Polynomial (PolyR m) :=
    (evalSq (Polynomial.X * (1 + Polynomial.X))).toRingHom.comp (evalSqOne m).toRingHom
  let rhsHom : PolyR m →+* Polynomial (PolyR m) :=
    (Polynomial.eval₂RingHom (evalSq (1 + Polynomial.X)).toRingHom Polynomial.X).comp
      (evalSq (Polynomial.X ^ 2)).toRingHom
  change lhsHom f = rhsHom f
  have heq : lhsHom = rhsHom := by
    apply MvPolynomial.ringHom_ext
    · intro a
      simp [lhsHom, rhsHom, evalSq, evalSqOne, MvPolynomial.algebraMap_eq]
    · intro i
      simp only [lhsHom, rhsHom, RingHom.coe_comp, Function.comp_apply,
        AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom,
        evalSqOne, evalSq, MvPolynomial.aeval_X, map_add, map_pow,
        Polynomial.coe_eval₂RingHom, Polynomial.eval₂_add, Polynomial.eval₂_mul,
        Polynomial.eval₂_pow, Polynomial.eval₂_C, Polynomial.eval₂_X]
      set x : Polynomial (PolyR m) := Polynomial.C (MvPolynomial.X i)
      set s : Polynomial (PolyR m) := Polynomial.X
      have h1 : (x + s * (1 + s) * x ^ 2) ^ 2 = x ^ 2 + (s * (1 + s)) ^ 2 * x ^ 4 := by
        rw [add_sq_zmod2, mul_pow, ← pow_mul]
      have h2 : (s * (1 + s)) ^ 2 = s ^ 2 + s ^ 4 := by
        rw [mul_pow, add_sq_zmod2, one_pow]
        ring
      have h3 : (x + (1 + s) * x ^ 2) ^ 2 = x ^ 2 + (1 + s ^ 2) * x ^ 4 := by
        rw [add_sq_zmod2, mul_pow, add_sq_zmod2, one_pow, ← pow_mul]
      rw [h1, h2, h3]
      ring
  exact RingHom.congr_fun heq f

/-- The Steenrod operations `sqOp` on `MvPolynomial (Fin m) (ZMod 2)` satisfy every mod-2 Adem relation. -/
lemma sqOp_adem {m : ℕ} (a b : ℕ) (hab : a < 2 * b) (f : PolyR m) :
    sqOp a (sqOp b f) =
      ∑ j ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) • sqOp (a + b - j) (sqOp j f) := by
  -- Reduce to homogeneous monomials `f = monomial e c` by linearity
  suffices hmon : ∀ (d : ℕ) (g : PolyR m), IsHom d g →
      sqOp a (sqOp b g) =
        ∑ j ∈ Finset.range (a / 2 + 1),
          (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) • sqOp (a + b - j) (sqOp j g) by
    rw [f.as_sum, map_sum, map_sum]
    conv_rhs =>
      arg 2
      ext j
      rw [map_sum, map_sum, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun e _ => ?_
    refine hmon (e.sum (fun _ v => v)) (MvPolynomial.monomial e (MvPolynomial.coeff e f)) ?_
    intro e' he'
    rw [MvPolynomial.coeff_monomial] at he'
    split_ifs at he' with heq
    · subst heq; rfl
    · exact (he' rfl).elim
  intro d g hg
  -- Choose D strictly larger than all relevant degrees
  let D₀ := max ((evalSq Polynomial.X g).natDegree + 1) (a + b + 1)
  let D := D₀ + (Finset.range D₀).sup (fun q => (evalSq Polynomial.X (sqOp q g)).natDegree) + 1
  have hDg : (evalSq Polynomial.X g).natDegree < D := by omega
  have hDab : a + b < D := by omega
  have hDq : ∀ q < D, (evalSq Polynomial.X (sqOp q g)).natDegree < D := by
    intro q hq
    by_cases hq0 : q < D₀
    · have hle : (evalSq Polynomial.X (sqOp q g)).natDegree ≤
          (Finset.range D₀).sup (fun r => (evalSq Polynomial.X (sqOp r g)).natDegree) :=
        Finset.le_sup (f := fun r => (evalSq Polynomial.X (sqOp r g)).natDegree)
          (Finset.mem_range.mpr hq0)
      omega
    · have hzero : sqOp q g = 0 := by
        rw [sqOp_apply]
        exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      rw [hzero, map_zero, Polynomial.natDegree_zero]
      omega
  -- Expand both sides of Bullett-Macdonald over `Finset.range D × Finset.range D`
  have hBM := bullett_macdonald_hom g
  have hLHS_exp : evalSq (Polynomial.X * (1 + Polynomial.X)) (evalSqOne m g) =
      ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        Polynomial.C (sqOp p (sqOp q g)) * (Polynomial.X * (1 + Polynomial.X)) ^ p := by
    rw [evalSqOne_eq_sum_range g hDg, map_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    exact evalSq_eq_sum_range _ (sqOp q g) (hDq q (Finset.mem_range.mp hq))
  have hRHS_exp : Polynomial.eval₂ (evalSq (1 + Polynomial.X)).toRingHom Polynomial.X
      (evalSq (Polynomial.X ^ 2) g) =
      ∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        Polynomial.C (sqOp p (sqOp q g)) * ((1 + Polynomial.X) ^ p * Polynomial.X ^ (2 * q)) := by
    rw [evalSq_eq_sum_range (Polynomial.X ^ 2) g hDg]
    change Polynomial.eval₂RingHom (evalSq (1 + Polynomial.X)).toRingHom Polynomial.X _ = _
    rw [map_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    rw [map_mul, map_pow, map_pow, Polynomial.coe_eval₂RingHom, Polynomial.eval₂_C,
      Polynomial.eval₂_X]
    change evalSq (1 + Polynomial.X) (sqOp q g) * (Polynomial.X ^ 2) ^ q = _
    rw [evalSq_eq_sum_range (1 + Polynomial.X) (sqOp q g) (hDq q (Finset.mem_range.mp hq)),
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← pow_mul, mul_assoc]
  rw [hLHS_exp, hRHS_exp] at hBM
  -- Multiply both sides by (1 + X)^M where M = 2^L - 1 - a and L = a + b + 1
  let L := a + b + 1
  have haL : a < 2 ^ L := lt_of_le_of_lt (by omega : a ≤ a + b + 1) Nat.lt_two_pow_self
  let M := 2 ^ L - 1 - a
  have hBM_mul := congrArg (fun P => (P * (1 + Polynomial.X) ^ M).coeff a) hBM
  simp only [Finset.sum_mul, Polynomial.finsetSum_coeff] at hBM_mul
  -- Evaluate the coefficient at `a` of each summand on both sides
  have hcoeff_L : ∀ q p,
      (Polynomial.C (sqOp p (sqOp q g)) * (Polynomial.X * (1 + Polynomial.X)) ^ p *
        (1 + Polynomial.X) ^ M).coeff a =
      (if p ≤ a then (Nat.choose (p + M) (a - p) : ZMod 2) else 0) • sqOp p (sqOp q g) := by
    intro q p
    have h1 : Polynomial.C (sqOp p (sqOp q g)) * (Polynomial.X * (1 + Polynomial.X)) ^ p *
        (1 + Polynomial.X) ^ M =
        Polynomial.C (sqOp p (sqOp q g)) * (Polynomial.X ^ p * (Polynomial.X + 1) ^ (p + M)) := by
      rw [mul_pow, pow_add, add_comm (1 : Polynomial (PolyR m)) Polynomial.X]
      ring
    rw [h1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with hpa
    · rw [Polynomial.coeff_X_add_one_pow, Algebra.smul_def, mul_comm, map_natCast]
    · simp
  have hcoeff_R : ∀ q p,
      (Polynomial.C (sqOp p (sqOp q g)) * ((1 + Polynomial.X) ^ p * Polynomial.X ^ (2 * q)) *
        (1 + Polynomial.X) ^ M).coeff a =
      (if 2 * q ≤ a then (Nat.choose (p + M) (a - 2 * q) : ZMod 2) else 0) • sqOp p (sqOp q g) := by
    intro q p
    have h1 : Polynomial.C (sqOp p (sqOp q g)) * ((1 + Polynomial.X) ^ p * Polynomial.X ^ (2 * q)) *
        (1 + Polynomial.X) ^ M =
        Polynomial.C (sqOp p (sqOp q g)) * (Polynomial.X ^ (2 * q) * (Polynomial.X + 1) ^ (p + M)) := by
      rw [pow_add, add_comm (1 : Polynomial (PolyR m)) Polynomial.X]
      ring
    rw [h1, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow_mul']
    split_ifs with h2q
    · rw [Polynomial.coeff_X_add_one_pow, Algebra.smul_def, mul_comm, map_natCast]
    · simp
  simp only [hcoeff_L, hcoeff_R] at hBM_mul
  -- Check coefficient-by-coefficient in `MvPolynomial (Fin m) (ZMod 2)`
  apply MvPolynomial.ext
  intro e'
  by_cases hdeg : e'.sum (fun _ v => v) = d + (a + b)
  · -- Take `MvPolynomial.coeff e'` of `hBM_mul`: only `p + q = a + b` survives!
    have hkill : ∀ q p, p + q ≠ a + b → MvPolynomial.coeff e' (sqOp p (sqOp q g)) = 0 := by
      intro q p hne
      by_contra hnz
      have hh : IsHom (d + q + p) (sqOp p (sqOp q g)) :=
        isHom_sqOp_of_isHom (isHom_sqOp_of_isHom hg q) p
      have heq := hh e' hnz
      omega
    have hce := congrArg (MvPolynomial.coeff e') hBM_mul
    simp only [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul] at hce
    -- Simplify LHS of `hce`: only `(q, p) = (b, a)` survives
    have hL_eval : (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        (if p ≤ a then (Nat.choose (p + M) (a - p) : ZMod 2) else 0) •
          MvPolynomial.coeff e' (sqOp p (sqOp q g))) =
        MvPolynomial.coeff e' (sqOp a (sqOp b g)) := by
      rw [Finset.sum_eq_single b]
      · rw [Finset.sum_eq_single a]
        · simp
        · intro p _ hpa
          by_cases hle : p ≤ a
          · have hne : p + b ≠ a + b := by omega
            rw [hkill b p hne, smul_zero]
          · simp [hle]
        · intro haD
          exact (haD (Finset.mem_range.mpr (by omega))).elim
      · intro q _ hqb
        refine Finset.sum_eq_zero fun p _ => ?_
        by_cases hle : p ≤ a
        · by_cases hsum : p + q = a + b
          · have hp_lt : p < a := by omega
            have hk_pos : 0 < a - p := by omega
            have hk_lt : a - p < 2 ^ L := by omega
            have hpm : p + M = 2 ^ L - 1 - (a - p) := by
              dsimp only [M]
              omega
            rw [if_pos hle, hpm, choose_two_pow_sub_one_sub_eq_zero L (a - p) hk_pos hk_lt,
              zero_smul]
          · rw [hkill q p hsum, smul_zero]
        · simp [hle]
      · intro hbD
        exact (hbD (Finset.mem_range.mpr (by omega))).elim
    -- Simplify RHS of `hce`: only `q ≤ a / 2` and `p = a + b - q` survive
    have hR_eval : (∑ q ∈ Finset.range D, ∑ p ∈ Finset.range D,
        (if 2 * q ≤ a then (Nat.choose (p + M) (a - 2 * q) : ZMod 2) else 0) •
          MvPolynomial.coeff e' (sqOp p (sqOp q g))) =
        ∑ j ∈ Finset.range (a / 2 + 1),
          (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) •
            MvPolynomial.coeff e' (sqOp (a + b - j) (sqOp j g)) := by
      have hsub : Finset.range (a / 2 + 1) ⊆ Finset.range D := by
        intro j hj
        rw [Finset.mem_range] at hj ⊢
        omega
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        have h2j : 2 * j ≤ a := by omega
        rw [Finset.sum_eq_single (a + b - j)]
        · have hpm : a + b - j + M = 2 ^ L + (b - j - 1) := by
            dsimp only [M]
            omega
          have hlt : a - 2 * j < 2 ^ L := by omega
          rw [if_pos h2j, hpm, choose_two_pow_add_eq L (b - j - 1) (a - 2 * j) hlt]
        · intro p _ hp
          have hne : p + j ≠ a + b := by omega
          rw [hkill j p hne, smul_zero]
        · intro hnot
          exact (hnot (Finset.mem_range.mpr (by omega))).elim
      · intro q _ hq
        rw [Finset.mem_range] at hq
        refine Finset.sum_eq_zero fun p _ => ?_
        have hnot : ¬ (2 * q ≤ a) := by omega
        simp [hnot]
    rw [hL_eval, hR_eval] at hce
    simpa [MvPolynomial.coeff_sum, MvPolynomial.coeff_smul] using hce
  · -- Degree mismatch: both sides have `coeff e' = 0`
    have hL0 : MvPolynomial.coeff e' (sqOp a (sqOp b g)) = 0 := by
      by_contra hnz
      have hh := isHom_sqOp_of_isHom (isHom_sqOp_of_isHom hg b) a e' hnz
      omega
    have hR0 : MvPolynomial.coeff e' (∑ j ∈ Finset.range (a / 2 + 1),
        (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) • sqOp (a + b - j) (sqOp j g)) = 0 := by
      rw [MvPolynomial.coeff_sum]
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [Finset.mem_range] at hj
      rw [MvPolynomial.coeff_smul]
      have h0 : MvPolynomial.coeff e' (sqOp (a + b - j) (sqOp j g)) = 0 := by
        by_contra hnz
        have hh := isHom_sqOp_of_isHom (isHom_sqOp_of_isHom hg j) (a + b - j) e' hnz
        omega
      rw [h0, smul_zero]
    rw [hL0, hR0]

/-- Representation of `WordAlgebra` as `ZMod 2`-linear endomorphisms of `PolyR m`. -/
noncomputable def steenrodRep (m : ℕ) :
    WordAlgebra →ₐ[ZMod 2] Module.End (ZMod 2) (PolyR m) :=
  FreeAlgebra.lift (ZMod 2) (fun n => sqOp (m := m) n)

lemma steenrodRep_Sq (m n : ℕ) : steenrodRep m (Sq n) = sqOp (m := m) n :=
  FreeAlgebra.lift_ι_apply _ _

lemma steenrodRep_sqWord (m : ℕ) : ∀ I : List ℕ, ∀ f : PolyR m,
    steenrodRep m (sqWord I) f = I.foldr (fun k acc => sqOp k acc) f := by
  intro I
  induction I with
  | nil =>
    intro f
    simp [sqWord]
  | cons a I' ih =>
    intro f
    simp only [sqWord, List.map_cons, List.prod_cons, map_mul, Module.End.mul_apply,
      steenrodRep_Sq, List.foldr_cons]
    exact congrArg (sqOp a) (ih f)

lemma ademIdeal_le_ker_steenrodRep (m : ℕ) :
    ademIdeal ≤ TwoSidedIdeal.ker (steenrodRep m) := by
  rw [ademIdeal, TwoSidedIdeal.span_le]
  intro r hr
  change r ∈ TwoSidedIdeal.ker (steenrodRep m)
  rw [TwoSidedIdeal.mem_ker]
  rcases hr with hr0 | ⟨a, b, hab, rfl⟩
  · rw [Set.mem_singleton_iff] at hr0
    subst hr0
    rw [map_sub, map_one, steenrodRep_Sq, sqOp_zero_eq_id]
    exact sub_self _
  · unfold ademRelation
    rw [map_sub, map_mul, map_sum, steenrodRep_Sq, steenrodRep_Sq]
    apply LinearMap.ext
    intro f
    simp only [LinearMap.sub_apply, Module.End.mul_apply, LinearMap.sum_apply,
      LinearMap.zero_apply, map_smul, map_mul, steenrodRep_Sq, LinearMap.smul_apply]
    rw [sqOp_adem a b hab f, sub_self]

/-! ### Section 3: Power-of-two monomials, greedy `Pi.Lex` leading term, and linear independence -/

/-- The Finsupp corresponding to `r ↦ 2 ^ (c r)`. -/
noncomputable def powTwoExp {m : ℕ} (c : Fin m → ℕ) : Fin m →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun r => 2 ^ c r)

lemma powTwoExp_apply {m : ℕ} (c : Fin m → ℕ) (r : Fin m) :
    powTwoExp c r = 2 ^ c r := rfl

lemma powTwoExp_injective {m : ℕ} : Function.Injective (powTwoExp (m := m)) := by
  intro c₁ c₂ h
  ext r
  have hr : 2 ^ c₁ r = 2 ^ c₂ r := by
    have := congrArg (fun f : Fin m →₀ ℕ => f r) h
    simpa [powTwoExp_apply] using this
  exact Nat.pow_right_injective (by norm_num : 1 < 2) hr

/-- The monomial `∏ r : Fin m, X_r ^ (2 ^ c r)` in `PolyR m`. -/
noncomputable def powTwoMon {m : ℕ} (c : Fin m → ℕ) : PolyR m :=
  MvPolynomial.monomial (powTwoExp c) 1

lemma powTwoMon_eq_prod {m : ℕ} (c : Fin m → ℕ) :
    powTwoMon c = ∏ r : Fin m, (MvPolynomial.X r : PolyR m) ^ (2 ^ c r) := by
  rw [MvPolynomial.prod_X_pow]
  unfold powTwoMon
  apply congrArg (fun e => MvPolynomial.monomial e (1 : ZMod 2))
  ext r
  simp [powTwoExp_apply]

lemma sqOp_powTwoMon {m : ℕ} (k : ℕ) (c : Fin m → ℕ) :
    sqOp k (powTwoMon c) =
      ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin m) => (∑ r ∈ S, 2 ^ c r) = k),
        powTwoMon (fun r => c r + if r ∈ S then 1 else 0) := by
  rw [sqOp_apply, powTwoMon_eq_prod, map_prod]
  have hterm : ∀ r : Fin m,
      evalSq (m := m) Polynomial.X ((MvPolynomial.X r : PolyR m) ^ (2 ^ c r)) =
        Polynomial.X ^ (2 ^ c r) * Polynomial.C ((MvPolynomial.X r : PolyR m) ^ (2 ^ (c r + 1))) +
        Polynomial.C ((MvPolynomial.X r : PolyR m) ^ (2 ^ c r)) := by
    intro r
    rw [map_pow]
    simp only [evalSq, MvPolynomial.aeval_X]
    rw [add_pow_two_pow_zmod2, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
      ← pow_mul, add_comm]
    have h2 : 2 * 2 ^ c r = 2 ^ (c r + 1) := by rw [pow_succ, mul_comm]
    rw [h2]
  simp_rw [hterm]
  rw [Fintype.prod_add]
  rw [Polynomial.finsetSum_coeff]
  have hS : ∀ S : Finset (Fin m),
      ((∏ r ∈ S, Polynomial.X ^ (2 ^ c r) *
          Polynomial.C ((MvPolynomial.X r : PolyR m) ^ (2 ^ (c r + 1)))) *
        ∏ r ∈ Sᶜ, Polynomial.C ((MvPolynomial.X r : PolyR m) ^ (2 ^ c r))).coeff k =
      if (∑ r ∈ S, 2 ^ c r) = k then powTwoMon (fun r => c r + if r ∈ S then 1 else 0) else 0 := by
    intro S
    rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, mul_assoc,
      ← map_prod Polynomial.C, ← map_prod Polynomial.C, ← Polynomial.C_mul,
      Polynomial.coeff_X_pow_mul']
    have hprod_eq : (∏ r ∈ S, (MvPolynomial.X r : PolyR m) ^ (2 ^ (c r + 1))) *
        (∏ r ∈ Sᶜ, (MvPolynomial.X r : PolyR m) ^ (2 ^ c r)) =
        powTwoMon (fun r => c r + if r ∈ S then 1 else 0) := by
      rw [powTwoMon_eq_prod]
      have hsplit := (Finset.prod_mul_prod_compl S
        (fun r : Fin m => (MvPolynomial.X r : PolyR m) ^ (2 ^ (c r + if r ∈ S then 1 else 0)))).symm
      rw [hsplit]
      congr 1
      · refine Finset.prod_congr rfl fun r hr => ?_
        simp [hr]
      · refine Finset.prod_congr rfl fun r hr => ?_
        have hnr : r ∉ S := Finset.mem_compl.mp hr
        simp [hnr]
    rw [hprod_eq, Polynomial.coeff_C]
    by_cases hsum : (∑ r ∈ S, 2 ^ c r) = k
    · rw [if_pos hsum, if_pos hsum.le, if_pos (by omega)]
    · rw [if_neg hsum]
      by_cases hle : (∑ r ∈ S, 2 ^ c r) ≤ k
      · rw [if_pos hle, if_neg (by omega)]
      · rw [if_neg hle]
  simp_rw [hS]
  rw [Finset.sum_filter]

/-- Excess of a sequence: `e([]) = 0`, `e([b]) = b`, `e(a :: b :: I) = (a - 2*b) + e(b :: I)`. -/
def excess : List ℕ → ℕ
  | [] => 0
  | [b] => b
  | a :: b :: rest => (a - 2 * b) + excess (b :: rest)

lemma excess_le_sum : ∀ I : List ℕ, excess I ≤ I.sum
  | [] => le_rfl
  | [b] => by simp [excess]
  | a :: b :: rest => by
    have ih := excess_le_sum (b :: rest)
    simp only [excess, List.sum_cons] at ih ⊢
    omega

lemma excess_tail_le : ∀ (a : ℕ) (I : List ℕ), excess I ≤ excess (a :: I)
  | _, [] => Nat.zero_le _
  | _, _ :: _ => by simp [excess]

lemma excess_pos_of_admissible : ∀ {I : List ℕ}, I ≠ [] → Admissible I → 0 < excess I
  | [], hne, _ => (hne rfl).elim
  | [b], _, hadm => by
    have hb : 0 < b := hadm.1 b List.mem_cons_self
    simpa [excess] using hb
  | a :: b :: rest, _, hadm => by
    have hadm' : Admissible (b :: rest) :=
      ⟨fun x hx => hadm.1 x (List.mem_cons_of_mem a hx),
        by
          have hch := (List.isChain_cons_iff _ a (b :: rest)).mp hadm.2
          rcases hch with hnil | ⟨b', rest', _, hch', heq⟩
          · exact (List.cons_ne_nil _ _ hnil).elim
          · rcases List.cons.inj heq with ⟨rfl, rfl⟩
            exact hch'⟩
    have ih := excess_pos_of_admissible (List.cons_ne_nil b rest) hadm'
    simp only [excess]
    omega

/-- Greedy leading power-of-two exponent vector for an admissible word `I`. -/
def leadExp (m : ℕ) : List ℕ → (Fin m → ℕ)
  | [] => 0
  | i :: I' => fun r => leadExp m I' r + if r.val < excess (i :: I') then 1 else 0

lemma leadExp_eq_zero_of_ge (m : ℕ) :
    ∀ (I : List ℕ) (r : Fin m), excess I ≤ r.val → leadExp m I r = 0
  | [], _, _ => rfl
  | i :: I', r, hr => by
    have htail : excess I' ≤ r.val := le_trans (excess_tail_le i I') hr
    have ih := leadExp_eq_zero_of_ge m I' r htail
    simp [leadExp, ih, Nat.not_lt.mpr hr]

lemma card_filter_lt (m t : ℕ) (ht : t ≤ m) :
    (Finset.univ.filter (fun r : Fin m => r.val < t)).card = t := by
  have heq : (Finset.univ.filter (fun r : Fin m => r.val < t)).image Fin.val = Finset.range t := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_range]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro hx; exact ⟨⟨x, lt_of_lt_of_le hx ht⟩, hx, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Finset.card_range]

lemma card_filter_Ico (m s t : ℕ) (_hs : s ≤ t) (ht : t ≤ m) :
    (Finset.univ.filter (fun r : Fin m => s ≤ r.val ∧ r.val < t)).card = t - s := by
  have heq : (Finset.univ.filter (fun r : Fin m => s ≤ r.val ∧ r.val < t)).image Fin.val =
      Finset.Ico s t := by
    ext x
    simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico]
    constructor
    · rintro ⟨r, hr, rfl⟩; exact hr
    · intro hx; exact ⟨⟨x, lt_of_lt_of_le hx.2 ht⟩, hx, rfl⟩
  rw [← Finset.card_image_of_injective _ Fin.val_injective, heq, Nat.card_Ico]

lemma sum_two_pow_leadExp (m : ℕ) :
    ∀ (i : ℕ) (I' : List ℕ), Admissible (i :: I') → excess (i :: I') ≤ m →
      (∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < excess (i :: I')),
        2 ^ leadExp m I' r) = i := by
  intro i I'
  induction I' generalizing i with
  | nil =>
    intro _ hm
    simp only [leadExp, Pi.zero_apply, pow_zero, Finset.sum_const, smul_eq_mul, mul_one]
    exact card_filter_lt m (excess [i]) hm
  | cons c rest ih =>
    intro hadm hm
    have hch := (List.isChain_cons_iff _ i (c :: rest)).mp hadm.2
    have h2ci : 2 * c ≤ i := by
      rcases hch with hnil | ⟨c', rest', hrel, _, heq⟩
      · exact (List.cons_ne_nil _ _ hnil).elim
      · rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact hrel
    have hadm' : Admissible (c :: rest) :=
      ⟨fun x hx => hadm.1 x (List.mem_cons_of_mem i hx), by
        rcases hch with hnil | ⟨c', rest', _, hch', heq⟩
        · exact (List.cons_ne_nil _ _ hnil).elim
        · rcases List.cons.inj heq with ⟨rfl, rfl⟩
          exact hch'⟩
    set s := excess (c :: rest)
    set t := excess (i :: c :: rest)
    have hst : s ≤ t := excess_tail_le i (c :: rest)
    have ht_eq : t = (i - 2 * c) + s := rfl
    have hsplit : Finset.univ.filter (fun r : Fin m => r.val < t) =
        Finset.univ.filter (fun r : Fin m => r.val < s) ∪
        Finset.univ.filter (fun r : Fin m => s ≤ r.val ∧ r.val < t) := by
      ext r
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and]
      omega
    have hdisj : Disjoint
        (Finset.univ.filter (fun r : Fin m => r.val < s))
        (Finset.univ.filter (fun r : Fin m => s ≤ r.val ∧ r.val < t)) := by
      rw [Finset.disjoint_left]
      intro r hr1 hr2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr1 hr2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have hsum1 : (∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < s),
        2 ^ leadExp m (c :: rest) r) = 2 * c := by
      have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin m => r.val < s),
          2 ^ leadExp m (c :: rest) r = 2 * 2 ^ leadExp m rest r := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        have hr' : r.val < excess (c :: rest) := hr
        simp only [leadExp, if_pos hr', pow_succ, mul_comm]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ih c hadm' (le_trans hst hm)]
    have hsum2 : (∑ r ∈ Finset.univ.filter (fun r : Fin m => s ≤ r.val ∧ r.val < t),
        2 ^ leadExp m (c :: rest) r) = i - 2 * c := by
      have hterm : ∀ r ∈ Finset.univ.filter (fun r : Fin m => s ≤ r.val ∧ r.val < t),
          2 ^ leadExp m (c :: rest) r = 1 := by
        intro r hr
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hr
        rw [leadExp_eq_zero_of_ge m (c :: rest) r hr.1, pow_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul, mul_one,
        card_filter_Ico m s t hst hm]
      omega
    rw [hsum1, hsum2]
    omega

/-- Injectivity of `leadExp m` on admissible lists of excess at most `m`. -/
lemma leadExp_injective {m : ℕ} {I J : List ℕ}
    (hI : Admissible I) (hJ : Admissible J)
    (hIm : excess I ≤ m) (hJm : excess J ≤ m)
    (heq : leadExp m I = leadExp m J) : I = J := by
  induction I generalizing J with
  | nil =>
    cases J with
    | nil => rfl
    | cons j J' =>
      have hj_pos : 0 < excess (j :: J') := excess_pos_of_admissible (List.cons_ne_nil j J') hJ
      have hm_pos : 0 < m := lt_of_lt_of_le hj_pos hJm
      have h0 := congrFun heq ⟨0, hm_pos⟩
      simp [leadExp, hj_pos] at h0
  | cons i I' ih =>
    cases J with
    | nil =>
      have hi_pos : 0 < excess (i :: I') := excess_pos_of_admissible (List.cons_ne_nil i I') hI
      have hm_pos : 0 < m := lt_of_lt_of_le hi_pos hIm
      have h0 := congrFun heq ⟨0, hm_pos⟩
      simp [leadExp, hi_pos] at h0
    | cons j J' =>
      have hrec : ∀ (a : ℕ) (K : List ℕ), Admissible (a :: K) → excess (a :: K) ≤ m →
          (∀ r : Fin m, leadExp m (a :: K) r - 1 = leadExp m K r) ∧
          (∑ r : Fin m, if 0 < leadExp m (a :: K) r then 2 ^ (leadExp m (a :: K) r - 1) else 0) = a := by
        intro a K hK hKm
        have hsub : ∀ r : Fin m, leadExp m (a :: K) r - 1 = leadExp m K r := by
          intro r
          by_cases hr : r.val < excess (a :: K)
          · simp [leadExp, hr]
          · have hge : excess (a :: K) ≤ r.val := Nat.le_of_not_lt hr
            have h0 : leadExp m K r = 0 :=
              leadExp_eq_zero_of_ge m K r (le_trans (excess_tail_le a K) hge)
            simp [leadExp, hr, h0]
        refine ⟨hsub, ?_⟩
        have hiff : ∀ r : Fin m, 0 < leadExp m (a :: K) r ↔ r.val < excess (a :: K) := by
          intro r
          by_cases hr : r.val < excess (a :: K)
          · simp [leadExp, hr]
          · have hge : excess (a :: K) ≤ r.val := Nat.le_of_not_lt hr
            rw [leadExp_eq_zero_of_ge m (a :: K) r hge]
            simp [hr]
        have hsum_eq : (∑ r : Fin m, if 0 < leadExp m (a :: K) r then
            2 ^ (leadExp m (a :: K) r - 1) else 0) =
            ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < excess (a :: K)),
              2 ^ leadExp m K r := by
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun r _ => ?_
          simp only [hiff r, hsub r]
        rw [hsum_eq]
        exact sum_two_pow_leadExp m a K hK hKm
      have hIrec := hrec i I' hI hIm
      have hJrec := hrec j J' hJ hJm
      have hij : i = j := by
        rw [← hIrec.2, ← hJrec.2, heq]
      have htail_eq : leadExp m I' = leadExp m J' := by
        ext r
        rw [← hIrec.1 r, ← hJrec.1 r, heq]
      have hI' : Admissible I' :=
        ⟨fun x hx => hI.1 x (List.mem_cons_of_mem i hx), by
          cases I' with
          | nil => exact List.isChain_nil
          | cons c rest =>
            have hch := (List.isChain_cons_iff _ i (c :: rest)).mp hI.2
            rcases hch with hnil | ⟨c', rest', _, hch', heq'⟩
            · exact (List.cons_ne_nil _ _ hnil).elim
            · rcases List.cons.inj heq' with ⟨rfl, rfl⟩
              exact hch'⟩
      have hJ' : Admissible J' :=
        ⟨fun x hx => hJ.1 x (List.mem_cons_of_mem j hx), by
          cases J' with
          | nil => exact List.isChain_nil
          | cons c rest =>
            have hch := (List.isChain_cons_iff _ j (c :: rest)).mp hJ.2
            rcases hch with hnil | ⟨c', rest', _, hch', heq'⟩
            · exact (List.cons_ne_nil _ _ hnil).elim
            · rcases List.cons.inj heq' with ⟨rfl, rfl⟩
              exact hch'⟩
      have htail : I' = J' := ih hI' hJ'
        (le_trans (excess_tail_le i I') hIm) (le_trans (excess_tail_le j J') hJm) htail_eq
      rw [hij, htail]

/-- Greedy lexicographic step lemma: for `c' ≤_lex c` (where `c` vanishes past `t`) and any subset
    `S` of weight `∑_{r ∈ S} 2^(c' r) = ∑_{r < t} 2^(c r)`, we have `c' + 1_S ≤_lex c + 1_{<t}`
    with equality iff `c' = c` and `S = {r | r < t}`. -/
lemma lex_step_le {m t : ℕ} {c c' : Fin m → ℕ} {S : Finset (Fin m)}
    (hc_zero : ∀ r : Fin m, t ≤ r.val → c r = 0)
    (hle : toLex c' ≤ toLex c)
    (hwt : (∑ r ∈ S, 2 ^ c' r) = ∑ r ∈ Finset.univ.filter (fun r : Fin m => r.val < t), 2 ^ c r) :
    let cnext : Fin m → ℕ := fun r => c r + if r.val < t then 1 else 0
    let c'next : Fin m → ℕ := fun r => c' r + if r ∈ S then 1 else 0
    toLex c'next ≤ toLex cnext ∧
      (c'next = cnext ↔ c' = c ∧ S = Finset.univ.filter (fun r : Fin m => r.val < t)) := by
  intro cnext c'next
  set T : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => r.val < t)
  rcases lt_or_eq_of_le hle with hlt | heq
  · -- Case 1: `toLex c' < toLex c` gives strict inequality `toLex c'next < toLex cnext`
    obtain ⟨r₀, hagree, hlt₀⟩ := hlt
    have hlt₀' : c' r₀ < c r₀ := hlt₀
    have hr₀_lt : r₀.val < t := by
      by_contra hge
      have h0 : c r₀ = 0 := hc_zero r₀ (Nat.le_of_not_lt hge)
      omega
    have hstrict : toLex c'next < toLex cnext := by
      have hle_prefix : ∀ r : Fin m, r < r₀ → c'next r ≤ cnext r := by
        intro r hr
        have hrt : r.val < t := lt_trans hr hr₀_lt
        have heqr : c' r = c r := hagree r hr
        dsimp only [c'next, cnext]
        rw [heqr, if_pos hrt]
        split_ifs <;> omega
      have hlt_r₀ : c'next r₀ < cnext r₀ := by
        dsimp only [c'next, cnext]
        rw [if_pos hr₀_lt]
        split_ifs <;> omega
      -- Pick least index `r₁ ≤ r₀` where `c'next r₁ ≠ cnext r₁`
      let D : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => c'next r ≠ cnext r)
      have hD_ne : D.Nonempty := ⟨r₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_r₀.ne⟩⟩
      let r₁ := D.min' hD_ne
      have hr₁_mem : r₁ ∈ D := Finset.min'_mem D hD_ne
      have hr₁_ne : c'next r₁ ≠ cnext r₁ := (Finset.mem_filter.mp hr₁_mem).2
      have hr₁_le : r₁ ≤ r₀ := Finset.min'_le D r₀ (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hlt_r₀.ne⟩)
      refine ⟨r₁, fun r hr => ?_, ?_⟩
      · by_contra hne
        have := Finset.min'_le D r (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
        exact not_lt.mpr this hr
      · rcases lt_or_eq_of_le hr₁_le with hr₁_lt | rfl
        · exact lt_of_le_of_ne (hle_prefix r₁ hr₁_lt) hr₁_ne
        · exact hlt_r₀
    refine ⟨hstrict.le, ?_⟩
    constructor
    · intro hEq
      exact (hstrict.ne (congrArg toLex hEq)).elim
    · rintro ⟨rfl, _⟩
      exact (lt_irrefl _ hlt₀').elim
  · -- Case 2: `c' = c`
    have hc_eq : c' = c := toLex.injective heq
    subst c'
    by_cases hST : S = T
    · subst hST
      have hEq : c'next = cnext := by
        ext r
        simp only [c'next, cnext, T, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨by rw [hEq], ⟨fun _ => ⟨rfl, rfl⟩, fun _ => hEq⟩⟩
    · -- `S ≠ T` and equal positive weights imply `¬ (T ⊆ S)`, so ∃ least `r₀ ∈ T \ S`
      have hnot_sub : ¬ T ⊆ S := by
        intro hsub
        have hdiff : (S \ T).Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty, Finset.sdiff_eq_empty_iff_subset] at hemp
          exact hST (Finset.Subset.antisymm hemp hsub)
        obtain ⟨r, hr⟩ := hdiff
        have hsum_split : (∑ x ∈ S, 2 ^ c x) = (∑ x ∈ T, 2 ^ c x) + ∑ x ∈ S \ T, 2 ^ c x := by
          rw [← Finset.sum_sdiff hsub, add_comm]
        have hpos : 0 < ∑ x ∈ S \ T, 2 ^ c x := by
          have h1 : 0 < 2 ^ c r := by positivity
          have h2 : 2 ^ c r ≤ ∑ x ∈ S \ T, 2 ^ c x :=
            Finset.single_le_sum (f := fun x => 2 ^ c x) (fun _ _ => Nat.zero_le _) hr
          omega
        omega
      have hdiff_ne : (T \ S).Nonempty := by
        rwa [Finset.sdiff_nonempty]
      let r₀ := (T \ S).min' hdiff_ne
      have hr₀_mem : r₀ ∈ T \ S := Finset.min'_mem _ hdiff_ne
      have hr₀_T : r₀.val < t := (Finset.mem_filter.mp (Finset.mem_sdiff.mp hr₀_mem).1).2
      have hr₀_notS : r₀ ∉ S := (Finset.mem_sdiff.mp hr₀_mem).2
      have hstrict : toLex c'next < toLex cnext := by
        refine ⟨r₀, fun r hr => ?_, ?_⟩
        · have hrt : r.val < t := lt_trans hr hr₀_T
          have hrS : r ∈ S := by
            by_contra hrnot
            have hr_mem : r ∈ T \ S :=
              Finset.mem_sdiff.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrt⟩, hrnot⟩
            exact not_lt.mpr (Finset.min'_le _ r hr_mem) hr
          change c'next r = cnext r
          simp only [c'next, cnext, if_pos hrS, if_pos hrt]
        · change c'next r₀ < cnext r₀
          simp only [c'next, cnext, if_neg hr₀_notS, if_pos hr₀_T]
          omega
      refine ⟨hstrict.le, ?_⟩
      constructor
      · intro hEq
        exact (hstrict.ne (congrArg toLex hEq)).elim
      · rintro ⟨_, hEqS⟩
        exact (hST hEqS).elim

/-- Main Serre leading-monomial theorem: for any admissible `I` with `excess I ≤ m`,
    `steenrodRep m (sqWord I) (powTwoMon 0)` is a sum of `powTwoMon c` with `toLex c ≤ toLex (leadExp m I)`,
    and has coefficient `1` at `powTwoMon (leadExp m I)`. -/
lemma steenrodRep_sqWord_lead {m : ℕ} :
    ∀ (I : List ℕ), Admissible I → excess I ≤ m →
      ∃ rest : Finset (Fin m → ℕ),
        (∀ c ∈ rest, toLex c < toLex (leadExp m I)) ∧
        steenrodRep m (sqWord I) (powTwoMon 0) =
          powTwoMon (leadExp m I) + ∑ c ∈ rest, powTwoMon c := by
  intro I
  induction I with
  | nil =>
    intro _ _
    refine ⟨∅, by simp, ?_⟩
    simp [sqWord, leadExp]
  | cons i I' ih =>
    intro hadm hm
    have hadm' : Admissible I' :=
      ⟨fun x hx => hadm.1 x (List.mem_cons_of_mem i hx), by
        cases I' with
        | nil => exact List.isChain_nil
        | cons c rest =>
          have hch := (List.isChain_cons_iff _ i (c :: rest)).mp hadm.2
          rcases hch with hnil | ⟨c', rest', _, hch', heq'⟩
          · exact (List.cons_ne_nil _ _ hnil).elim
          · rcases List.cons.inj heq' with ⟨rfl, rfl⟩
            exact hch'⟩
    have hm' : excess I' ≤ m := le_trans (excess_tail_le i I') hm
    obtain ⟨rest', hrest'_lt, hrep'⟩ := ih hadm' hm'
    have hstep : steenrodRep m (sqWord (i :: I')) (powTwoMon 0) =
        sqOp i (powTwoMon (leadExp m I')) + ∑ c ∈ rest', sqOp i (powTwoMon c) := by
      rw [steenrodRep_sqWord, List.foldr_cons, ← steenrodRep_sqWord, hrep', map_add, map_sum]
    set t := excess (i :: I')
    set T : Finset (Fin m) := Finset.univ.filter (fun r : Fin m => r.val < t)
    have hwtT : (∑ r ∈ T, 2 ^ leadExp m I' r) = i := sum_two_pow_leadExp m i I' hadm hm
    have hc_zero : ∀ r : Fin m, t ≤ r.val → leadExp m I' r = 0 := fun r hr =>
      leadExp_eq_zero_of_ge m I' r (le_trans (excess_tail_le i I') hr)
    -- Helper: convert any finite sum of `powTwoMon`s into a `Finset` sum mod 2
    have cancel_list : ∀ (L : List (Fin m → ℕ)),
        ∃ F : Finset (Fin m → ℕ), (∀ x ∈ F, x ∈ L) ∧
          (L.map powTwoMon).sum = ∑ x ∈ F, powTwoMon x := by
      intro L
      induction L with
      | nil => exact ⟨∅, by simp, by simp⟩
      | cons x L' ihL =>
        obtain ⟨F, hFL, hFsum⟩ := ihL
        by_cases hx : x ∈ F
        · refine ⟨F.erase x, fun y hy => List.mem_cons_of_mem x (hFL y (Finset.mem_of_mem_erase hy)), ?_⟩
          rw [List.map_cons, List.sum_cons, hFsum, ← Finset.add_sum_erase _ _ hx, ← add_assoc,
            add_self_zero, zero_add]
        · refine ⟨insert x F, fun y hy => ?_, ?_⟩
          · rcases Finset.mem_insert.mp hy with rfl | hy'
            · exact List.mem_cons_self
            · exact List.mem_cons_of_mem x (hFL y hy')
          · rw [List.map_cons, List.sum_cons, hFsum, Finset.sum_insert hx]
    -- Split `sqOp i (powTwoMon (leadExp m I'))` into the leading term `S = T` plus strictly smaller terms
    let W_lead := Finset.univ.filter (fun S : Finset (Fin m) => (∑ r ∈ S, 2 ^ leadExp m I' r) = i)
    have hT_mem : T ∈ W_lead := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hwtT⟩
    have hlead_split : sqOp i (powTwoMon (leadExp m I')) =
        powTwoMon (leadExp m (i :: I')) +
        ∑ S ∈ W_lead.erase T, powTwoMon (fun r => leadExp m I' r + if r ∈ S then 1 else 0) := by
      rw [sqOp_powTwoMon, ← Finset.add_sum_erase _ _ hT_mem]
      congr 1
      apply congrArg powTwoMon
      ext r
      simp [leadExp, T, t]
    -- Build the list of all non-leading exponent vectors and cancel duplicates mod 2
    let L₁ : List (Fin m → ℕ) :=
      (W_lead.erase T).toList.map (fun S => fun r => leadExp m I' r + if r ∈ S then 1 else 0)
    let L₂ : List (Fin m → ℕ) :=
      rest'.toList.flatMap fun c =>
        (Finset.univ.filter (fun S : Finset (Fin m) => (∑ r ∈ S, 2 ^ c r) = i)).toList.map
          (fun S => fun r => c r + if r ∈ S then 1 else 0)
    obtain ⟨rest, hrest_mem, hrest_sum⟩ := cancel_list (L₁ ++ L₂)
    refine ⟨rest, ?_, ?_⟩
    · intro x hx
      have hx' := hrest_mem x hx
      rw [List.mem_append] at hx'
      rcases hx' with h1 | h2
      · rw [List.mem_map] at h1
        obtain ⟨S, hS_mem, rfl⟩ := h1
        rw [Finset.mem_toList, Finset.mem_erase] at hS_mem
        have hwtS : (∑ r ∈ S, 2 ^ leadExp m I' r) = ∑ r ∈ T, 2 ^ leadExp m I' r := by
          rw [hwtT]
          exact (Finset.mem_filter.mp hS_mem.2).2
        have hls := lex_step_le hc_zero le_rfl hwtS
        refine lt_of_le_of_ne hls.1 ?_
        intro heq_lex
        have hEq := toLex.injective heq_lex
        exact hS_mem.1 (hls.2.mp hEq).2
      · rw [List.mem_flatMap] at h2
        obtain ⟨c, hc_mem, hS_in⟩ := h2
        rw [Finset.mem_toList] at hc_mem
        rw [List.mem_map] at hS_in
        obtain ⟨S, hS_mem, rfl⟩ := hS_in
        rw [Finset.mem_toList, Finset.mem_filter] at hS_mem
        have hlt_c : toLex c < toLex (leadExp m I') := hrest'_lt c hc_mem
        have hwtS : (∑ r ∈ S, 2 ^ c r) = ∑ r ∈ T, 2 ^ leadExp m I' r := by
          rw [hwtT]; exact hS_mem.2
        have hls := lex_step_le hc_zero hlt_c.le hwtS
        refine lt_of_le_of_ne hls.1 ?_
        intro heq_lex
        have hEq := toLex.injective heq_lex
        exact hlt_c.ne (congrArg toLex (hls.2.mp hEq).1)
    · rw [hstep, hlead_split, add_assoc, ← hrest_sum, List.map_append, List.sum_append]
      congr 1
      congr 1
      · simp only [L₁, List.map_map]
        rw [finset_sum_eq_toList_map_sum]
        rfl
      · have hflat : ∀ (s : Finset (Fin m → ℕ)),
            ((s.toList.flatMap fun c =>
              (Finset.univ.filter (fun S : Finset (Fin m) => (∑ r ∈ S, 2 ^ c r) = i)).toList.map
                (fun S => fun r => c r + if r ∈ S then 1 else 0)).map powTwoMon).sum =
            ∑ c ∈ s, sqOp i (powTwoMon c) := by
          intro s
          rw [← finset_sum_eq_toList_map_sum]
          induction s.toList with
          | nil => simp
          | cons c cs ihc =>
            rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons,
              ihc, sqOp_powTwoMon]
            congr 1
            rw [List.map_map, finset_sum_eq_toList_map_sum]
            rfl
        exact (hflat rest').symm

/-- Linear independence of admissible monomials `sqWord I` modulo `ademIdeal`. -/
lemma admissible_linear_independent (T : Finset (List ℕ))
    (hT : ∀ J ∈ T, Admissible J)
    (hmem : (∑ J ∈ T, sqWord J) ∈ ademIdeal) : T = ∅ := by
  by_contra hne
  have hnonempty : T.Nonempty := Finset.nonempty_iff_ne_empty.mpr hne
  let m : ℕ := 1 + ∑ J ∈ T, J.sum
  have hker : steenrodRep m (∑ J ∈ T, sqWord J) = 0 :=
    (TwoSidedIdeal.mem_ker _).mp (ademIdeal_le_ker_steenrodRep m hmem)
  have hzero : (∑ J ∈ T, steenrodRep m (sqWord J) (powTwoMon 0)) = 0 := by
    have := LinearMap.congr_fun hker (powTwoMon 0)
    simpa [map_sum] using this
  have hTm : ∀ J ∈ T, excess J ≤ m := by
    intro J hJ
    have h1 : excess J ≤ J.sum := excess_le_sum J
    have h2 : J.sum ≤ ∑ K ∈ T, K.sum :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) hJ
    omega
  -- Pick `J₀ ∈ T` maximizing `toLex (leadExp m J₀)`
  obtain ⟨J₀, hJ₀_mem, hJ₀_max⟩ :=
    Finset.exists_max_image T (fun J => toLex (leadExp m J)) hnonempty
  -- Compute coefficient of `powTwoExp (leadExp m J₀)` in `∑ J ∈ T, steenrodRep m (sqWord J) (powTwoMon 0)`
  have hcoeff_zero : MvPolynomial.coeff (powTwoExp (leadExp m J₀))
      (∑ J ∈ T, steenrodRep m (sqWord J) (powTwoMon 0)) = 0 := by
    rw [hzero, MvPolynomial.coeff_zero]
  rw [MvPolynomial.coeff_sum] at hcoeff_zero
  have hterm_eq : ∀ J ∈ T,
      MvPolynomial.coeff (powTwoExp (leadExp m J₀)) (steenrodRep m (sqWord J) (powTwoMon 0)) =
      if J = J₀ then 1 else 0 := by
    intro J hJ
    obtain ⟨rest, hrest_lt, hrep⟩ := steenrodRep_sqWord_lead J (hT J hJ) (hTm J hJ)
    rw [hrep, MvPolynomial.coeff_add, MvPolynomial.coeff_sum]
    have hrest_zero : ∀ c ∈ rest,
        MvPolynomial.coeff (powTwoExp (leadExp m J₀)) (powTwoMon c) = 0 := by
      intro c hc
      unfold powTwoMon
      rw [MvPolynomial.coeff_monomial, if_neg]
      intro heq_exp
      have hc_eq : c = leadExp m J₀ := powTwoExp_injective heq_exp
      have h1 : toLex c < toLex (leadExp m J) := hrest_lt c hc
      have h2 : toLex (leadExp m J) ≤ toLex (leadExp m J₀) := hJ₀_max J hJ
      rw [hc_eq] at h1
      exact not_lt.mpr h2 h1
    rw [Finset.sum_eq_zero hrest_zero, add_zero]
    unfold powTwoMon
    rw [MvPolynomial.coeff_monomial]
    by_cases hJJ₀ : J = J₀
    · subst hJJ₀
      simp
    · rw [if_neg hJJ₀, if_neg]
      intro heq_exp
      have hlead_eq : leadExp m J = leadExp m J₀ := powTwoExp_injective heq_exp
      exact hJJ₀ (leadExp_injective (hT J hJ) (hT J₀ hJ₀_mem) (hTm J hJ) (hTm J₀ hJ₀_mem) hlead_eq)
  rw [Finset.sum_congr rfl hterm_eq] at hcoeff_zero
  simp [hJ₀_mem] at hcoeff_zero

/-! ### Section 4: Admissible telescoping bound and inductive Adem expansion -/

lemma admissible_tail {a : ℕ} {I : List ℕ} (h : Admissible (a :: I)) : Admissible I := by
  refine ⟨fun x hx => h.1 x (List.mem_cons_of_mem a hx), ?_⟩
  cases I with
  | nil => exact List.isChain_nil
  | cons b rest =>
    have hch := (List.isChain_cons_iff _ a (b :: rest)).mp h.2
    rcases hch with hnil | ⟨b', rest', _, hch', heq⟩
    · exact (List.cons_ne_nil _ _ hnil).elim
    · rcases List.cons.inj heq with ⟨rfl, rfl⟩
      exact hch'

lemma admissible_head_pos {a : ℕ} {I : List ℕ} (h : Admissible (a :: I)) : 0 < a :=
  h.1 a List.mem_cons_self

lemma admissible_cons_of_le {a : ℕ} {I : List ℕ} (ha : 0 < a) (hI : Admissible I)
    (hhead : ∀ b rest, I = b :: rest → 2 * b ≤ a) : Admissible (a :: I) := by
  refine ⟨fun x hx => ?_, ?_⟩
  · rcases List.mem_cons.mp hx with rfl | hx'
    · exact ha
    · exact hI.1 x hx'
  · cases I with
    | nil => exact List.isChain_singleton a
    | cons b rest =>
      rw [List.isChain_cons_iff]
      right
      exact ⟨b, rest, hhead b rest rfl, hI.2, rfl⟩

lemma getLastD_cons_of_ne_nil (a : ℕ) {I : List ℕ} (hI : I ≠ []) :
    (a :: I).getLast?.getD 0 = I.getLast?.getD 0 := by
  cases I with
  | nil => exact (hI rfl).elim
  | cons b rest => rfl

lemma getLastD_pos_of_admissible {I : List ℕ} (hI : I ≠ []) (hadm : Admissible I) :
    0 < I.getLast?.getD 0 := by
  cases I with
  | nil => exact (hI rfl).elim
  | cons a rest =>
    have hmem : (a :: rest).getLast (List.cons_ne_nil a rest) ∈ a :: rest :=
      List.getLast_mem _
    have heq : (a :: rest).getLast?.getD 0 = (a :: rest).getLast (List.cons_ne_nil a rest) := by
      rw [List.getLast?_eq_getLast_of_ne_nil (List.cons_ne_nil a rest)]
      rfl
    rw [heq]
    exact hadm.1 _ hmem

/-- Lemma 0 (Telescoping sum bound for admissible lists):
    for any admissible `b :: I'` with `I' ≠ []`, `I'.sum + I'.last ≤ b`. -/
lemma admissible_tail_sum_add_last_le :
    ∀ {b : ℕ} {I' : List ℕ}, Admissible (b :: I') → I' ≠ [] →
      I'.sum + I'.getLast?.getD 0 ≤ b := by
  intro b I'
  induction I' generalizing b with
  | nil => intro _ hne; exact (hne rfl).elim
  | cons c rest ih =>
    intro hadm _
    have hch := (List.isChain_cons_iff _ b (c :: rest)).mp hadm.2
    have h2cb : 2 * c ≤ b := by
      rcases hch with hnil | ⟨c', rest', hrel, _, heq⟩
      · exact (List.cons_ne_nil _ _ hnil).elim
      · rcases List.cons.inj heq with ⟨rfl, rfl⟩
        exact hrel
    cases rest with
    | nil =>
      simp only [List.sum_cons, List.sum_nil, add_zero]
      change c + c ≤ b
      omega
    | cons d rest' =>
      have hadm' : Admissible (c :: d :: rest') := admissible_tail hadm
      have hrec := ih hadm' (List.cons_ne_nil d rest')
      rw [List.sum_cons, getLastD_cons_of_ne_nil c (List.cons_ne_nil d rest')]
      omega

lemma ademIdeal_sum_mem {ι : Type*} (s : Finset ι) (F : ι → WordAlgebra)
    (hF : ∀ i ∈ s, F i ∈ ademIdeal) : (∑ i ∈ s, F i) ∈ ademIdeal := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact ademIdeal.add_mem (hF a (Finset.mem_insert_self a s))
      (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

lemma ademIdeal_list_sum_mem {α : Type*} (L : List α) (F : α → WordAlgebra)
    (hF : ∀ x ∈ L, F x ∈ ademIdeal) : (L.map F).sum ∈ ademIdeal := by
  induction L with
  | nil => simp
  | cons x L' ih =>
    rw [List.map_cons, List.sum_cons]
    exact ademIdeal.add_mem (hF x List.mem_cons_self)
      (ih fun y hy => hF y (List.mem_cons_of_mem x hy))

lemma sq0_sub_one_mem_ademIdeal : Sq 0 - 1 ∈ ademIdeal :=
  TwoSidedIdeal.subset_span (Or.inl (Set.mem_singleton _))

lemma ademRelation_mem_ademIdeal {a b : ℕ} (hab : a < 2 * b) :
    ademRelation a b ∈ ademIdeal :=
  TwoSidedIdeal.subset_span (Or.inr ⟨a, b, hab, rfl⟩)

lemma ademRelation_filter_mem {a b : ℕ} (hab : a < 2 * b) :
    Sq a * Sq b -
      ∑ j ∈ (Finset.range (a / 2 + 1)).filter
        (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0),
        Sq (a + b - j) * Sq j ∈ ademIdeal := by
  have hrel := ademRelation_mem_ademIdeal hab
  unfold ademRelation at hrel
  have hsum_eq : (∑ j ∈ Finset.range (a / 2 + 1),
      ((Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) • (Sq (a + b - j) * Sq j))) =
      ∑ j ∈ (Finset.range (a / 2 + 1)).filter
        (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0),
        Sq (a + b - j) * Sq j := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun j _ => ?_
    rcases zmod2_eq_zero_or_one (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) with h0 | h1
    · simp [h0]
    · simp [h1]
  rwa [hsum_eq] at hrel

lemma sqWord_cons (a : ℕ) (I : List ℕ) : sqWord (a :: I) = Sq a * sqWord I := by
  simp [sqWord]

/-- Helper: given an expansion `Sq j * sqWord K' ≡ L₁ j` for each `j ∈ Jset` and
    `Sq (a + b - j) * sqWord K ≡ L₂ j K` for each `K ∈ L₁ j`, combining them via `ademRelation a b`
    yields an expansion of `Sq a * sqWord (b :: K')`. -/
lemma combine_adem_step {a b : ℕ} (hab : a < 2 * b) (K' : List ℕ)
    (L₁ : ℕ → List (List ℕ)) (L₂ : ℕ → List ℕ → List (List ℕ))
    (h1 : ∀ j ∈ (Finset.range (a / 2 + 1)).filter
        (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0),
      Sq j * sqWord K' - ((L₁ j).map sqWord).sum ∈ ademIdeal)
    (h2 : ∀ j ∈ (Finset.range (a / 2 + 1)).filter
        (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0),
      ∀ K ∈ L₁ j, Sq (a + b - j) * sqWord K - ((L₂ j K).map sqWord).sum ∈ ademIdeal) :
    let Jset := (Finset.range (a / 2 + 1)).filter
      (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0)
    let L := Jset.toList.flatMap fun j => (L₁ j).flatMap (fun K => L₂ j K)
    Sq a * sqWord (b :: K') - (L.map sqWord).sum ∈ ademIdeal := by
  intro Jset L
  have hrel : Sq a * sqWord (b :: K') -
      ∑ j ∈ Jset, Sq (a + b - j) * (Sq j * sqWord K') ∈ ademIdeal := by
    have hmul := ademIdeal.mul_mem_right _ (sqWord K') (ademRelation_filter_mem hab)
    rw [sub_mul, Finset.sum_mul] at hmul
    have h1eq : Sq a * Sq b * sqWord K' = Sq a * sqWord (b :: K') := by
      rw [sqWord_cons, mul_assoc]
    have h2eq : (∑ j ∈ Jset, Sq (a + b - j) * Sq j * sqWord K') =
        ∑ j ∈ Jset, Sq (a + b - j) * (Sq j * sqWord K') :=
      Finset.sum_congr rfl fun j _ => mul_assoc _ _ _
    rwa [h1eq, h2eq] at hmul
  have hstep_each : ∀ j ∈ Jset,
      Sq (a + b - j) * (Sq j * sqWord K') -
        (((L₁ j).flatMap (fun K => L₂ j K)).map sqWord).sum ∈ ademIdeal := by
    intro j hj
    have ha1 := ademIdeal.mul_mem_left (Sq (a + b - j)) _ (h1 j hj)
    rw [mul_sub] at ha1
    have hflat_eq : ∀ (M : List (List ℕ)),
        Sq (a + b - j) * (M.map sqWord).sum -
          ((M.flatMap (fun K => L₂ j K)).map sqWord).sum =
        (M.map fun K => Sq (a + b - j) * sqWord K - ((L₂ j K).map sqWord).sum).sum := by
      intro M
      induction M with
      | nil => simp
      | cons K M' ihM =>
        rw [List.map_cons, List.sum_cons, mul_add, List.flatMap_cons, List.map_append,
          List.sum_append, List.map_cons, List.sum_cons, ← ihM]
        abel
    have ha2 : Sq (a + b - j) * ((L₁ j).map sqWord).sum -
        (((L₁ j).flatMap (fun K => L₂ j K)).map sqWord).sum ∈ ademIdeal := by
      rw [hflat_eq]
      exact ademIdeal_list_sum_mem (L₁ j) _ fun K hK => h2 j hj K hK
    have htot := ademIdeal.add_mem ha1 ha2
    rwa [sub_add_sub_cancel] at htot
  have hsum_step : (∑ j ∈ Jset, Sq (a + b - j) * (Sq j * sqWord K')) -
      (L.map sqWord).sum ∈ ademIdeal := by
    have hL_sum : (L.map sqWord).sum =
        ∑ j ∈ Jset, (((L₁ j).flatMap (fun K => L₂ j K)).map sqWord).sum := by
      rw [← finset_sum_eq_toList_map_sum]
      dsimp only [L]
      induction Jset.toList with
      | nil => simp
      | cons j js ihj =>
        rw [List.flatMap_cons, List.map_append, List.sum_append, List.map_cons, List.sum_cons, ihj]
    rw [hL_sum, ← Finset.sum_sub_distrib]
    exact ademIdeal_sum_mem Jset _ hstep_each
  have hfinal := ademIdeal.add_mem hrel hsum_step
  rwa [sub_add_sub_cancel] at hfinal

/-- Lemma 1 (Excess-length and last-index invariant for `a > I.sum`):
    every admissible word `J` in the expansion of `Sq a * sqWord I` has `|J| = |I| + 1`,
    and when `I ≠ []`, `min(I.last, a - I.sum + 1) ≤ J.last`. -/
lemma exists_expansion_of_gt_sum :
    ∀ (S : ℕ) (I : List ℕ), I.sum = S → Admissible I → ∀ (a : ℕ), I.sum < a →
      ∃ L : List (List ℕ),
        (Sq a * sqWord I - (L.map sqWord).sum ∈ ademIdeal) ∧
        (∀ J ∈ L, Admissible J ∧ J.sum = a + I.sum ∧ J.length = I.length + 1 ∧
          (I ≠ [] → min (I.getLast?.getD 0) (a - I.sum + 1) ≤ J.getLast?.getD 0)) := by
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro I hI_sum hI_adm a ha_gt
    cases I with
    | nil =>
      refine ⟨[[a]], ?_, ?_⟩
      · simp [sqWord]
      · intro J hJ
        simp only [List.mem_singleton] at hJ
        subst hJ
        have ha_pos : 0 < a := by simpa using ha_gt
        refine ⟨admissible_cons_of_le ha_pos ⟨by simp, List.isChain_nil⟩ (by simp),
          by simp, by simp, fun h => (h rfl).elim⟩
    | cons k₀ K' =>
      have hk₀_pos : 0 < k₀ := admissible_head_pos hI_adm
      by_cases h2k : 2 * k₀ ≤ a
      · -- Already admissible: `a :: k₀ :: K'`
        refine ⟨[a :: k₀ :: K'], ?_, ?_⟩
        · simp [sqWord]
        · intro J hJ
          simp only [List.mem_singleton] at hJ
          subst hJ
          refine ⟨admissible_cons_of_le (by omega) hI_adm ?_, by simp, by simp, ?_⟩
          · intro b rest hEq
            rcases List.cons.inj hEq with ⟨rfl, rfl⟩
            exact h2k
          · intro _
            rw [getLastD_cons_of_ne_nil a (List.cons_ne_nil k₀ K')]
            exact min_le_left _ _
      · -- Apply `ademRelation a k₀`
        have hab : a < 2 * k₀ := by omega
        have hk₀_lt_a : k₀ < a := by
          rw [List.sum_cons] at ha_gt
          omega
        set Jset := (Finset.range (a / 2 + 1)).filter
          (fun j => (Nat.choose (k₀ - j - 1) (a - 2 * j) : ZMod 2) ≠ 0)
        have hj_bounds : ∀ j ∈ Jset, 2 * j ≤ a ∧ a - k₀ + 1 ≤ j ∧ j < k₀ := by
          intro j hj
          have hmem := Finset.mem_filter.mp hj
          have h2j : 2 * j ≤ a := by
            have := Finset.mem_range.mp hmem.1
            omega
          have hchoose_ne : Nat.choose (k₀ - j - 1) (a - 2 * j) ≠ 0 := fun h0 => by
            apply hmem.2
            simp [h0]
          have hle : a - 2 * j ≤ k₀ - j - 1 := by
            by_contra hlt
            exact hchoose_ne (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hlt))
          have hjk : j < k₀ := by omega
          have hlb : a - k₀ + 1 ≤ j := by omega
          exact ⟨h2j, hlb, hjk⟩
        cases K' with
        | nil =>
          -- `I = [k₀]`: each `j ∈ Jset` gives the single admissible word `[a + k₀ - j, j]`
          let L : List (List ℕ) := Jset.toList.map fun j => [a + k₀ - j, j]
          refine ⟨L, ?_, ?_⟩
          · have hrel := ademRelation_filter_mem hab
            have hL_sum : (L.map sqWord).sum = ∑ j ∈ Jset, Sq (a + k₀ - j) * Sq j := by
              rw [← finset_sum_eq_toList_map_sum]
              dsimp only [L]
              induction Jset.toList with
              | nil => simp
              | cons j js ihj =>
                simp only [List.map_cons, List.map_nil, List.sum_cons, ihj, sqWord, List.prod_cons,
                  List.prod_nil, mul_one]
            rw [hL_sum]
            simpa [sqWord] using hrel
          · intro J hJ
            rw [List.mem_map] at hJ
            obtain ⟨j, hj_mem, rfl⟩ := hJ
            rw [Finset.mem_toList] at hj_mem
            obtain ⟨h2j, hlb, hjk⟩ := hj_bounds j hj_mem
            have hj_pos : 0 < j := by omega
            have h2j_le : 2 * j ≤ a + k₀ - j := by omega
            have hadm_J : Admissible [a + k₀ - j, j] :=
              admissible_cons_of_le (by omega)
                (admissible_cons_of_le hj_pos ⟨by simp, List.isChain_nil⟩ (by simp))
                (by intro b rest hEq; rcases List.cons.inj hEq with ⟨rfl, rfl⟩; exact h2j_le)
            refine ⟨hadm_J, ?_, by simp, ?_⟩
            · simp only [List.sum_cons, List.sum_nil, add_zero]
              omega
            · intro _
              simp only [List.sum_cons, List.sum_nil, add_zero]
              change min k₀ (a - k₀ + 1) ≤ j
              exact le_trans (min_le_right _ _) hlb
        | cons k₁ rest =>
          -- `K' = k₁ :: rest ≠ []`
          set K' := k₁ :: rest
          have hI_sum_eq : k₀ + K'.sum = S := by
            simpa [K', List.sum_cons] using hI_sum
          have hI_len_eq : (k₀ :: K').length = K'.length + 1 := rfl
          have hK'_ne : K' ≠ [] := List.cons_ne_nil k₁ rest
          have hK'_adm : Admissible K' := admissible_tail hI_adm
          have hK'_sum_lt : K'.sum < S := by omega
          have htele : K'.sum + K'.getLast?.getD 0 ≤ k₀ :=
            admissible_tail_sum_add_last_le hI_adm hK'_ne
          have hK'_last_pos : 0 < K'.getLast?.getD 0 :=
            getLastD_pos_of_admissible hK'_ne hK'_adm
          -- Step 1: for each `j ∈ Jset`, invoke IH on `(j, K')` since `j > K'.sum`
          have hex1 : ∀ j : ℕ, ∃ M : List (List ℕ),
              j ∈ Jset →
                (Sq j * sqWord K' - (M.map sqWord).sum ∈ ademIdeal) ∧
                (∀ L ∈ M, Admissible L ∧ L.sum = j + K'.sum ∧ L.length = K'.length + 1 ∧
                  min (K'.getLast?.getD 0) (j - K'.sum + 1) ≤ L.getLast?.getD 0) := by
            intro j
            by_cases hj : j ∈ Jset
            · obtain ⟨_, hlb, _⟩ := hj_bounds j hj
              have hj_gt : K'.sum < j := by
                have ha_gt' : k₀ + K'.sum < a := by simpa [K', List.sum_cons] using ha_gt
                omega
              obtain ⟨M, hM_id, hM_prop⟩ := ih K'.sum hK'_sum_lt K' rfl hK'_adm j hj_gt
              exact ⟨M, fun _ => ⟨hM_id, fun L hL =>
                let ⟨h1, h2, h3, h4⟩ := hM_prop L hL
                ⟨h1, h2, h3, h4 hK'_ne⟩⟩⟩
            · exact ⟨[], fun h => (hj h).elim⟩
          choose L₁ hL₁ using hex1
          -- Step 2: for each `j ∈ Jset` and `L ∈ L₁ j`, invoke IH on `(a + k₀ - j, L)`
          have hex2 : ∀ (j : ℕ) (L : List ℕ), ∃ M : List (List ℕ),
              j ∈ Jset → L ∈ L₁ j →
                (Sq (a + k₀ - j) * sqWord L - (M.map sqWord).sum ∈ ademIdeal) ∧
                (∀ J ∈ M, Admissible J ∧ J.sum = (a + k₀ - j) + L.sum ∧ J.length = L.length + 1 ∧
                  min (L.getLast?.getD 0) ((a + k₀ - j) - L.sum + 1) ≤ J.getLast?.getD 0) := by
            intro j L
            by_cases hj : j ∈ Jset
            · by_cases hL : L ∈ L₁ j
              · obtain ⟨h2j, _, hjk⟩ := hj_bounds j hj
                obtain ⟨hL_adm, hL_sum, hL_len, _⟩ := (hL₁ j hj).2 L hL
                have hL_ne : L ≠ [] := by
                  intro hnil
                  rw [hnil] at hL_len
                  simp at hL_len
                have hL_sum_lt : L.sum < S := by omega
                have hA_gt : L.sum < a + k₀ - j := by omega
                obtain ⟨M, hM_id, hM_prop⟩ := ih L.sum hL_sum_lt L rfl hL_adm (a + k₀ - j) hA_gt
                exact ⟨M, fun _ _ => ⟨hM_id, fun J hJ =>
                  let ⟨h1, h2, h3, h4⟩ := hM_prop J hJ
                  ⟨h1, h2, h3, h4 hL_ne⟩⟩⟩
              · exact ⟨[], fun _ h => (hL h).elim⟩
            · exact ⟨[], fun h _ => (hj h).elim⟩
          choose L₂ hL₂ using hex2
          let Ltot := Jset.toList.flatMap fun j => (L₁ j).flatMap (fun L => L₂ j L)
          refine ⟨Ltot, combine_adem_step hab K' L₁ L₂ (fun j hj => (hL₁ j hj).1)
            (fun j hj L hL => (hL₂ j L hj hL).1), ?_⟩
          intro J hJ
          rw [List.mem_flatMap] at hJ
          obtain ⟨j, hj_mem, hJ_in⟩ := hJ
          rw [Finset.mem_toList] at hj_mem
          rw [List.mem_flatMap] at hJ_in
          obtain ⟨L, hL_mem, hJ_mem⟩ := hJ_in
          obtain ⟨h2j, hlb, hjk⟩ := hj_bounds j hj_mem
          obtain ⟨_, hL_sum, hL_len, hL_last⟩ := (hL₁ j hj_mem).2 L hL_mem
          obtain ⟨hJ_adm, hJ_sum, hJ_len, hJ_last⟩ := (hL₂ j L hj_mem hL_mem).2 J hJ_mem
          refine ⟨hJ_adm, ?_, ?_, ?_⟩
          · change J.sum = a + (k₀ + K'.sum)
            omega
          · omega
          · intro _
            rw [getLastD_cons_of_ne_nil k₀ hK'_ne]
            have h1 : a - (k₀ :: K').sum + 1 ≤ j - K'.sum + 1 := by
              change a - (k₀ + K'.sum) + 1 ≤ j - K'.sum + 1
              omega
            have h2 : min (K'.getLast?.getD 0) (a - (k₀ :: K').sum + 1) ≤ L.getLast?.getD 0 :=
              le_trans (min_le_min_left _ h1) hL_last
            have h3 : K'.getLast?.getD 0 ≤ (a + k₀ - j) - L.sum + 1 := by
              rw [hL_sum]
              omega
            have h4 : min (K'.getLast?.getD 0) (a - (k₀ :: K').sum + 1) ≤
                (a + k₀ - j) - L.sum + 1 :=
              le_trans (min_le_left _ _) h3
            exact le_trans (le_min h2 h4) hJ_last

/-- Theorem 2 (General Adem expansion with last-index bound):
    for any `a : ℕ` and nonempty admissible `I`, there is an admissible expansion `L` of
    `Sq a * sqWord I` where every `J ∈ L` has `|J| ∈ {|I|, |I|+1}` and
    `|J| = |I| → I.last ≤ J.last`. -/
lemma exists_expansion :
    ∀ (S : ℕ) (I : List ℕ), I.sum = S → I ≠ [] → Admissible I → ∀ (a : ℕ),
      ∃ L : List (List ℕ),
        (Sq a * sqWord I - (L.map sqWord).sum ∈ ademIdeal) ∧
        (∀ J ∈ L, Admissible J ∧ J.sum = a + I.sum ∧
          (J.length = I.length ∨ J.length = I.length + 1) ∧
          (J.length = I.length → I.getLast?.getD 0 ≤ J.getLast?.getD 0)) := by
  intro S
  induction S using Nat.strong_induction_on with
  | h S ih =>
    intro I hI_sum hI_ne hI_adm a
    by_cases ha0 : a = 0
    · subst ha0
      refine ⟨[I], ?_, ?_⟩
      · have h := ademIdeal.mul_mem_right _ (sqWord I) sq0_sub_one_mem_ademIdeal
        rw [sub_mul, one_mul] at h
        simpa using h
      · intro J hJ
        simp only [List.mem_singleton] at hJ
        subst hJ
        exact ⟨hI_adm, by simp, Or.inl rfl, fun _ => le_rfl⟩
    · cases I with
      | nil => exact (hI_ne rfl).elim
      | cons b I' =>
        have hb_pos : 0 < b := admissible_head_pos hI_adm
        by_cases h2b : 2 * b ≤ a
        · refine ⟨[a :: b :: I'], ?_, ?_⟩
          · simp [sqWord]
          · intro J hJ
            simp only [List.mem_singleton] at hJ
            subst hJ
            refine ⟨admissible_cons_of_le (by omega) hI_adm ?_, by simp, Or.inr (by simp), ?_⟩
            · intro c rest hEq
              rcases List.cons.inj hEq with ⟨rfl, rfl⟩
              exact h2b
            · intro hlen
              simp at hlen
        · have hab : a < 2 * b := by omega
          set Jset := (Finset.range (a / 2 + 1)).filter
            (fun j => (Nat.choose (b - j - 1) (a - 2 * j) : ZMod 2) ≠ 0)
          have hj_bounds : ∀ j ∈ Jset, 2 * j ≤ a ∧ j < b := by
            intro j hj
            have hmem := Finset.mem_filter.mp hj
            have h2j : 2 * j ≤ a := by
              have := Finset.mem_range.mp hmem.1
              omega
            exact ⟨h2j, by omega⟩
          cases I' with
          | nil =>
            -- `I = [b]`: `j = 0` gives `[a + b]` (len 1, last = a + b ≥ b); `j > 0` gives `[a + b - j, j]` (len 2)
            let termList : ℕ → List ℕ := fun j => if j = 0 then [a + b] else [a + b - j, j]
            let L : List (List ℕ) := Jset.toList.map termList
            refine ⟨L, ?_, ?_⟩
            · have hrel := ademRelation_filter_mem hab
              have hterm_diff : ∀ j ∈ Jset,
                  Sq (a + b - j) * Sq j - sqWord (termList j) ∈ ademIdeal := by
                intro j _
                by_cases hj0 : j = 0
                · subst hj0
                  simp only [termList, ↓reduceIte, Nat.sub_zero, sqWord, List.map_singleton,
                    List.prod_singleton]
                  have h := ademIdeal.mul_mem_left (Sq (a + b)) _ sq0_sub_one_mem_ademIdeal
                  simpa [mul_sub] using h
                · simp only [termList, if_neg hj0, sqWord, List.map_cons, List.map_nil,
                    List.prod_cons, List.prod_nil, mul_one, sub_self]
                  exact ademIdeal.zero_mem
              have hsum_diff : (∑ j ∈ Jset, Sq (a + b - j) * Sq j) - (L.map sqWord).sum ∈ ademIdeal := by
                have hL_sum : (L.map sqWord).sum = ∑ j ∈ Jset, sqWord (termList j) := by
                  dsimp only [L]
                  rw [List.map_map, finset_sum_eq_toList_map_sum]
                  rfl
                rw [hL_sum, ← Finset.sum_sub_distrib]
                exact ademIdeal_sum_mem Jset _ hterm_diff
              have htot := ademIdeal.add_mem hrel hsum_diff
              rw [sub_add_sub_cancel] at htot
              simpa [sqWord] using htot
            · intro J hJ
              rw [List.mem_map] at hJ
              obtain ⟨j, hj_mem, rfl⟩ := hJ
              rw [Finset.mem_toList] at hj_mem
              obtain ⟨h2j, hjb⟩ := hj_bounds j hj_mem
              by_cases hj0 : j = 0
              · subst hj0
                simp only [termList, ↓reduceIte]
                refine ⟨admissible_cons_of_le (by omega) ⟨by simp, List.isChain_nil⟩ (by simp),
                  by simp, Or.inl rfl, ?_⟩
                intro _
                simp
              · simp only [termList, if_neg hj0]
                have hj_pos : 0 < j := by omega
                have h2j_le : 2 * j ≤ a + b - j := by omega
                have hadm_J : Admissible [a + b - j, j] :=
                  admissible_cons_of_le (by omega)
                    (admissible_cons_of_le hj_pos ⟨by simp, List.isChain_nil⟩ (by simp))
                    (by intro c rest hEq; rcases List.cons.inj hEq with ⟨rfl, rfl⟩; exact h2j_le)
                refine ⟨hadm_J, ?_, Or.inr rfl, ?_⟩
                · simp only [List.sum_cons, List.sum_nil, add_zero]
                  omega
                · intro hlen
                  simp at hlen
          | cons c rest =>
            -- `I' = c :: rest ≠ []`
            set I' := c :: rest
            have hI_sum_eq : b + I'.sum = S := by
              simpa [I', List.sum_cons] using hI_sum
            have hI_len_eq : (b :: I').length = I'.length + 1 := rfl
            have hI'_ne : I' ≠ [] := List.cons_ne_nil c rest
            have hI'_adm : Admissible I' := admissible_tail hI_adm
            have hI'_sum_lt : I'.sum < S := by omega
            have htele : I'.sum + I'.getLast?.getD 0 ≤ b :=
              admissible_tail_sum_add_last_le hI_adm hI'_ne
            have hI'_last_pos : 0 < I'.getLast?.getD 0 :=
              getLastD_pos_of_admissible hI'_ne hI'_adm
            -- Step 1: invoke IH on `(j, I')` for each `j ∈ Jset`
            have hex1 : ∀ j : ℕ, ∃ M : List (List ℕ),
                j ∈ Jset →
                  (Sq j * sqWord I' - (M.map sqWord).sum ∈ ademIdeal) ∧
                  (∀ K ∈ M, Admissible K ∧ K.sum = j + I'.sum ∧
                    (K.length = I'.length ∨ K.length = I'.length + 1) ∧
                    (K.length = I'.length → I'.getLast?.getD 0 ≤ K.getLast?.getD 0)) := by
              intro j
              by_cases hj : j ∈ Jset
              · obtain ⟨M, hM_id, hM_prop⟩ := ih I'.sum hI'_sum_lt I' rfl hI'_ne hI'_adm j
                exact ⟨M, fun _ => ⟨hM_id, hM_prop⟩⟩
              · exact ⟨[], fun h => (hj h).elim⟩
            choose L₁ hL₁ using hex1
            -- Step 2: invoke Lemma 1 (`exists_expansion_of_gt_sum`) on `(a + b - j, K)`
            have hex2 : ∀ (j : ℕ) (K : List ℕ), ∃ M : List (List ℕ),
                j ∈ Jset → K ∈ L₁ j →
                  (Sq (a + b - j) * sqWord K - (M.map sqWord).sum ∈ ademIdeal) ∧
                  (∀ J ∈ M, Admissible J ∧ J.sum = (a + b - j) + K.sum ∧ J.length = K.length + 1 ∧
                    min (K.getLast?.getD 0) ((a + b - j) - K.sum + 1) ≤ J.getLast?.getD 0) := by
              intro j K
              by_cases hj : j ∈ Jset
              · by_cases hK : K ∈ L₁ j
                · obtain ⟨h2j, hjb⟩ := hj_bounds j hj
                  obtain ⟨hK_adm, hK_sum, hK_len, _⟩ := (hL₁ j hj).2 K hK
                  have hK_ne : K ≠ [] := by
                    intro hnil
                    rw [hnil] at hK_len
                    rcases hK_len with h0 | h1
                    · exact hI'_ne (List.eq_nil_of_length_eq_zero h0.symm)
                    · simp at h1
                  have hA_gt : K.sum < a + b - j := by
                    rw [hK_sum]
                    omega
                  obtain ⟨M, hM_id, hM_prop⟩ :=
                    exists_expansion_of_gt_sum K.sum K rfl hK_adm (a + b - j) hA_gt
                  exact ⟨M, fun _ _ => ⟨hM_id, fun J hJ =>
                    let ⟨h1, h2, h3, h4⟩ := hM_prop J hJ
                    ⟨h1, h2, h3, h4 hK_ne⟩⟩⟩
                · exact ⟨[], fun _ h => (hK h).elim⟩
              · exact ⟨[], fun h _ => (hj h).elim⟩
            choose L₂ hL₂ using hex2
            let Ltot := Jset.toList.flatMap fun j => (L₁ j).flatMap (fun K => L₂ j K)
            refine ⟨Ltot, combine_adem_step hab I' L₁ L₂ (fun j hj => (hL₁ j hj).1)
              (fun j hj K hK => (hL₂ j K hj hK).1), ?_⟩
            intro J hJ
            rw [List.mem_flatMap] at hJ
            obtain ⟨j, hj_mem, hJ_in⟩ := hJ
            rw [Finset.mem_toList] at hj_mem
            rw [List.mem_flatMap] at hJ_in
            obtain ⟨K, hK_mem, hJ_mem⟩ := hJ_in
            obtain ⟨h2j, hjb⟩ := hj_bounds j hj_mem
            obtain ⟨_, hK_sum, hK_len, hK_last⟩ := (hL₁ j hj_mem).2 K hK_mem
            obtain ⟨hJ_adm, hJ_sum, hJ_len, hJ_last⟩ := (hL₂ j K hj_mem hK_mem).2 J hJ_mem
            refine ⟨hJ_adm, ?_, ?_, ?_⟩
            · change J.sum = a + (b + I'.sum)
              omega
            · rcases hK_len with hlen1 | hlen2
              · left; omega
              · right; omega
            · intro hlen_eq
              have hK_eq : K.length = I'.length := by
                have hlen_eq' : J.length = I'.length + 1 := by simpa [I', List.length_cons] using hlen_eq
                omega
              have h1 : I'.getLast?.getD 0 ≤ K.getLast?.getD 0 := hK_last hK_eq
              have h2 : I'.getLast?.getD 0 ≤ (a + b - j) - K.sum + 1 := by
                rw [hK_sum]
                omega
              rw [getLastD_cons_of_ne_nil b hI'_ne]
              exact le_trans (le_min h1 h2) hJ_last

/-! ### Section 5: Mod-2 cancellation and proof of `OMA.S_mo_497814.main` -/

lemma list_sum_eq_sum_oddSupport (L : List (List ℕ)) :
    ∃ S : Finset (List ℕ), (∀ J ∈ S, J ∈ L) ∧ (L.map sqWord).sum = ∑ J ∈ S, sqWord J := by
  induction L with
  | nil => exact ⟨∅, by simp, by simp⟩
  | cons x L' ih =>
    obtain ⟨S, hSL, hsum⟩ := ih
    by_cases hx : x ∈ S
    · refine ⟨S.erase x, fun J hJ => List.mem_cons_of_mem x (hSL J (Finset.mem_of_mem_erase hJ)), ?_⟩
      rw [List.map_cons, List.sum_cons, hsum, ← Finset.add_sum_erase _ _ hx, ← add_assoc,
        add_self_zero, zero_add]
    · refine ⟨insert x S, fun J hJ => ?_, ?_⟩
      · rcases Finset.mem_insert.mp hJ with rfl | hJ'
        · exact List.mem_cons_self
        · exact List.mem_cons_of_mem x (hSL J hJ')
      · rw [List.map_cons, List.sum_cons, hsum, Finset.sum_insert hx]

lemma sum_sub_sum_eq_sum_symmDiff (A B : Finset (List ℕ)) :
    (∑ J ∈ A, sqWord J) - (∑ J ∈ B, sqWord J) = ∑ J ∈ symmDiff A B, sqWord J := by
  rw [sub_eq_add_zmod2]
  have hA : (∑ J ∈ A, sqWord J) = (∑ J ∈ A \ B, sqWord J) + ∑ J ∈ A ∩ B, sqWord J := by
    rw [← Finset.sum_union (Finset.disjoint_sdiff_inter A B), Finset.sdiff_union_inter]
  have hB : (∑ J ∈ B, sqWord J) = (∑ J ∈ B \ A, sqWord J) + ∑ J ∈ A ∩ B, sqWord J := by
    rw [Finset.inter_comm A B, ← Finset.sum_union (Finset.disjoint_sdiff_inter B A),
      Finset.sdiff_union_inter]
  have hdisj : Disjoint (A \ B) (B \ A) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    exact (Finset.mem_sdiff.mp hx1).2 (Finset.mem_sdiff.mp hx2).1
  rw [hA, hB, show ((∑ J ∈ A \ B, sqWord J) + ∑ J ∈ A ∩ B, sqWord J) +
      ((∑ J ∈ B \ A, sqWord J) + ∑ J ∈ A ∩ B, sqWord J) =
      ((∑ J ∈ A \ B, sqWord J) + ∑ J ∈ B \ A, sqWord J) +
      ((∑ J ∈ A ∩ B, sqWord J) + ∑ J ∈ A ∩ B, sqWord J) by abel,
    add_self_zero, add_zero, ← Finset.sum_union hdisj, ← Finset.symmDiff_def]

end OMA.P_mo_497814

theorem OMA.solution : type_of% @OMA.S_mo_497814.main := by
  intro n I support hI_ne hI_adm hsupp_adm hmem J hJ_mem hJ_len
  obtain ⟨L, hL_ideal, hL_prop⟩ := OMA.P_mo_497814.exists_expansion I.sum I rfl hI_ne hI_adm n
  obtain ⟨S, hSL, hS_sum⟩ := OMA.P_mo_497814.list_sum_eq_sum_oddSupport L
  rw [hS_sum] at hL_ideal
  have hdiff : (∑ K ∈ support, OMA.S_mo_497814.sqWord K) -
      (∑ K ∈ S, OMA.S_mo_497814.sqWord K) ∈ OMA.S_mo_497814.ademIdeal := by
    have h := OMA.S_mo_497814.ademIdeal.sub_mem hL_ideal hmem
    have heq : (OMA.S_mo_497814.Sq n * OMA.S_mo_497814.sqWord I -
        ∑ K ∈ S, OMA.S_mo_497814.sqWord K) -
      (OMA.S_mo_497814.Sq n * OMA.S_mo_497814.sqWord I -
        ∑ K ∈ support, OMA.S_mo_497814.sqWord K) =
      (∑ K ∈ support, OMA.S_mo_497814.sqWord K) - ∑ K ∈ S, OMA.S_mo_497814.sqWord K := by
      abel
    rwa [heq] at h
  rw [OMA.P_mo_497814.sum_sub_sum_eq_sum_symmDiff] at hdiff
  have hSD_adm : ∀ K ∈ symmDiff support S, OMA.S_mo_497814.Admissible K := by
    intro K hK
    rw [Finset.mem_symmDiff] at hK
    rcases hK with ⟨h1, _⟩ | ⟨h2, _⟩
    · exact hsupp_adm K h1
    · exact (hL_prop K (hSL K h2)).1
  have hSD_empty : symmDiff support S = ∅ :=
    OMA.P_mo_497814.admissible_linear_independent (symmDiff support S) hSD_adm hdiff
  have hsupp_eq : support = S := symmDiff_eq_bot.mp hSD_empty
  rw [hsupp_eq] at hJ_mem
  exact (hL_prop J (hSL J hJ_mem)).2.2.2 hJ_len
