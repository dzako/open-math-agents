import OMAStatements.S_mo_195212

/-!
# Proof for MO 195212

Let `K = OMA.S_mo_195212.ResidueField = AlgebraicClosure (ZMod 2)` and define the
`K`-algebra automorphism `f : MvPolynomial K K →ₐ[K] MvPolynomial K K` by
`X x ↦ C x + X x`. Clearly `f` is injective (with left inverse
`X x ↦ X x - C x`).

Suppose `A` is an étale `(ZMod 2)`-algebra with a `(ZMod 2)`-algebra homomorphism
`g : A →ₐ[ZMod 2] K` and a lift `h : MvPolynomial K A →ₐ[A] MvPolynomial K A`
such that `map g (h p) = f (map g p)` for all `p`. Evaluating at `p = X x` and
taking the constant coefficient `coeff 0` gives `g (coeff 0 (h (X x))) = x` for
every `x : K`, so `g` is surjective. Because `A` is étale hence of finite type
over `ZMod 2`, `g` forces `K` to be of finite type over `ZMod 2`. Since every
element of `K` is algebraic over `ZMod 2`, every finitely generated subalgebra
of `K` over `ZMod 2` is finite, forcing `K` itself to be finite, contradicting
that the algebraically closed field `K` has a root of `∏ a : K, (X - C a) + 1`.
-/

private lemma finite_adjoin_of_finset
    (s : Finset OMA.S_mo_195212.ResidueField) :
    Finite (Algebra.adjoin (ZMod 2) (s : Set OMA.S_mo_195212.ResidueField)) := by
  classical
  let K := OMA.S_mo_195212.ResidueField
  induction s using Finset.induction_on with
  | empty =>
    rw [Finset.coe_empty]
    have hf : Function.Surjective
        (algebraMap (ZMod 2) (Algebra.adjoin (ZMod 2) (∅ : Set K))) := by
      rintro ⟨y, hy⟩
      rw [Algebra.adjoin_empty, Algebra.mem_bot] at hy
      obtain ⟨c, rfl⟩ := hy
      exact ⟨c, rfl⟩
    exact Finite.of_surjective _ hf
  | @insert x s hx ih =>
    have hx_alg : IsAlgebraic (ZMod 2) x := Algebra.IsAlgebraic.isAlgebraic x
    obtain ⟨f, hf_ne, hf_root⟩ := hx_alg
    let S := Algebra.adjoin (ZMod 2) (s : Set K)
    let _instS : Finite S := ih
    let n : ℕ := f.natDegree
    have hn_pos : 0 < n := by
      by_contra hle
      have hn0 : n = 0 := by omega
      have hfC : f = Polynomial.C (f.coeff 0) := Polynomial.eq_C_of_natDegree_eq_zero hn0
      have hc0 : f.coeff 0 ≠ 0 := by
        intro hc
        apply hf_ne
        rw [hfC, hc, map_zero]
      rw [hfC, Polynomial.aeval_C] at hf_root
      exact hc0 ((algebraMap (ZMod 2) K).injective (by simpa using hf_root))
    have hlc : f.leadingCoeff = 1 := by
      have hne : f.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hf_ne
      have hz2 : ∀ c : ZMod 2, c ≠ 0 → c = 1 := by decide
      exact hz2 f.leadingCoeff hne
    let Tset : Set K :=
      { y : K | ∃ c : Fin n → S, y = ∑ i : Fin n, (c i : K) * x ^ i.val }
    have hpow_n : x ^ n ∈ Tset := by
      have hsum :
          ∑ i ∈ Finset.range (n + 1), algebraMap (ZMod 2) K (f.coeff i) * x ^ i = 0 := by
        simpa [Algebra.smul_def] using
          (Polynomial.aeval_eq_sum_range' (Nat.lt_succ_self n) x).symm.trans hf_root
      rw [Finset.sum_range_succ] at hsum
      have htop : algebraMap (ZMod 2) K (f.coeff n) = 1 := by
        change algebraMap (ZMod 2) K f.leadingCoeff = 1
        rw [hlc, map_one]
      rw [htop, one_mul] at hsum
      refine ⟨fun i => -(algebraMap (ZMod 2) S (f.coeff i.val)), ?_⟩
      have hsum' :
          x ^ n = -∑ i ∈ Finset.range n, algebraMap (ZMod 2) K (f.coeff i) * x ^ i :=
        eq_neg_of_add_eq_zero_right hsum
      rw [hsum', ← Finset.sum_neg_distrib,
        Fin.sum_univ_eq_sum_range (fun i =>
          ((-(algebraMap (ZMod 2) S (f.coeff i)) : S) : K) * x ^ i) n]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp
      ring
    have hzero : (0 : K) ∈ Tset := ⟨0, by simp⟩
    have hadd : ∀ a ∈ Tset, ∀ b ∈ Tset, a + b ∈ Tset := by
      rintro a ⟨ca, rfl⟩ b ⟨cb, rfl⟩
      refine ⟨fun i => ca i + cb i, ?_⟩
      simp [Finset.sum_add_distrib, add_mul]
    have hsmul : ∀ (a : S) (y : K), y ∈ Tset → (a : K) * y ∈ Tset := by
      rintro a y ⟨c, rfl⟩
      refine ⟨fun i => a * c i, ?_⟩
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [mul_assoc]
    have hone : (1 : K) ∈ Tset := by
      refine ⟨fun i => if i.val = 0 then 1 else 0, ?_⟩
      have h0 : (⟨0, hn_pos⟩ : Fin n) ∈ Finset.univ := Finset.mem_univ _
      rw [Finset.sum_eq_single ⟨0, hn_pos⟩]
      · simp
      · intro i _ hi
        have hiv : i.val ≠ 0 := fun h => hi (Fin.ext h)
        simp [hiv]
      · intro habs
        exact absurd h0 habs
    have hsum_mem : ∀ {ι : Type} (u : Finset ι) (g : ι → K),
        (∀ j ∈ u, g j ∈ Tset) → ∑ j ∈ u, g j ∈ Tset := by
      intro ι u g hg
      induction u using Finset.induction_on with
      | empty => simpa using hzero
      | @insert j u hju ihu =>
        rw [Finset.sum_insert hju]
        exact hadd _ (hg j (Finset.mem_insert_self j u)) _
          (ihu fun k hk => hg k (Finset.mem_insert_of_mem hk))
    have hmul_x : ∀ y ∈ Tset, y * x ∈ Tset := by
      rintro y ⟨c, rfl⟩
      rw [Finset.sum_mul]
      refine hsum_mem Finset.univ _ fun i _ => ?_
      have hpow : (c i : K) * x ^ i.val * x = (c i : K) * x ^ (i.val + 1) := by
        rw [mul_assoc, ← pow_succ]
      rw [hpow]
      by_cases hlt : i.val + 1 < n
      · refine ⟨fun j => if j.val = i.val + 1 then c i else 0, ?_⟩
        rw [Finset.sum_eq_single ⟨i.val + 1, hlt⟩]
        · simp
        · intro j _ hj
          have hjv : j.val ≠ i.val + 1 := fun h => hj (Fin.ext h)
          simp [hjv]
        · intro habs
          exact absurd (Finset.mem_univ _) habs
      · have heq : i.val + 1 = n := by omega
        rw [heq]
        exact hsmul (c i) (x ^ n) hpow_n
    have hmul_pow : ∀ (k : ℕ) (y : K), y ∈ Tset → y * x ^ k ∈ Tset := by
      intro k
      induction k with
      | zero =>
        intro y hy
        simpa using hy
      | succ k ihk =>
        intro y hy
        rw [pow_succ, ← mul_assoc]
        exact hmul_x _ (ihk y hy)
    have hmul : ∀ a ∈ Tset, ∀ b ∈ Tset, a * b ∈ Tset := by
      rintro a ha b ⟨cb, rfl⟩
      rw [Finset.mul_sum]
      refine hsum_mem Finset.univ _ fun i _ => ?_
      have hassoc : a * ((cb i : K) * x ^ i.val) = ((cb i : K) * a) * x ^ i.val := by
        ring
      rw [hassoc]
      exact hmul_pow i.val _ (hsmul (cb i) a ha)
    let Tsub : Subalgebra (ZMod 2) K :=
      { carrier := Tset
        mul_mem' := fun ha hb => hmul _ ha _ hb
        one_mem' := hone
        add_mem' := fun ha hb => hadd _ ha _ hb
        zero_mem' := hzero
        algebraMap_mem' := fun r =>
          hsmul (algebraMap (ZMod 2) S r) 1 hone |> fun h => by simpa using h }
    have hle : Algebra.adjoin (ZMod 2) ((insert x s : Finset K) : Set K) ≤ Tsub := by
      refine Algebra.adjoin_le ?_
      intro z hz
      rw [Finset.coe_insert, Set.mem_insert_iff] at hz
      rcases hz with rfl | hzs
      · change z ∈ Tset
        simpa using hmul_x 1 hone
      · have hzs' : z ∈ S := Algebra.subset_adjoin hzs
        change z ∈ Tset
        simpa using hsmul ⟨z, hzs'⟩ 1 hone
    have hfinT : Finite Tsub := by
      refine Finite.of_surjective
        (fun c : Fin n → S => (⟨∑ i : Fin n, (c i : K) * x ^ i.val, ⟨c, rfl⟩⟩ : Tsub)) ?_
      rintro ⟨y, c, rfl⟩
      exact ⟨c, rfl⟩
    exact Finite.of_injective
      (fun y : Algebra.adjoin (ZMod 2) ((insert x s : Finset K) : Set K) =>
        (⟨y.1, hle y.2⟩ : Tsub))
      (fun y₁ y₂ h => Subtype.ext (by simpa using congrArg Subtype.val h))

theorem OMA.solution : type_of% @OMA.S_mo_195212.main := by
  let K := OMA.S_mo_195212.ResidueField
  let f : MvPolynomial K K →ₐ[K] MvPolynomial K K :=
    MvPolynomial.aeval (fun x : K => MvPolynomial.C x + MvPolynomial.X x)
  let inv : MvPolynomial K K →ₐ[K] MvPolynomial K K :=
    MvPolynomial.aeval (fun x : K => MvPolynomial.X x - MvPolynomial.C x)
  have hfinv : ∀ p : MvPolynomial K K, inv (f p) = p := by
    have hcomp : inv.comp f = AlgHom.id K (MvPolynomial K K) := by
      apply MvPolynomial.algHom_ext
      intro x
      simp [f, inv]
    intro p
    exact AlgHom.congr_fun hcomp p
  refine ⟨f, Function.LeftInverse.injective hfinv, ?_⟩
  intro A _ _ _ g ⟨h, hh⟩
  have hg_surj : Function.Surjective g := by
    intro x
    refine ⟨MvPolynomial.coeff 0 (h (MvPolynomial.X x)), ?_⟩
    have hEq := congrArg (MvPolynomial.coeff 0) (hh (MvPolynomial.X x))
    rw [MvPolynomial.map_X, MvPolynomial.coeff_map] at hEq
    change g (MvPolynomial.coeff 0 (h (MvPolynomial.X x))) =
      MvPolynomial.coeff 0 (f (MvPolynomial.X x)) at hEq
    rw [hEq]
    simp [f]
  have hft : Algebra.FiniteType (ZMod 2) K :=
    Algebra.FiniteType.of_surjective g hg_surj
  obtain ⟨s, hs⟩ := hft.out
  have hfin_adjoin : Finite (Algebra.adjoin (ZMod 2) (s : Set K)) :=
    finite_adjoin_of_finset s
  have hfin_K : Finite K := by
    refine Finite.of_surjective
      (fun y : Algebra.adjoin (ZMod 2) (s : Set K) => y.1) ?_
    intro x
    have hx : x ∈ Algebra.adjoin (ZMod 2) (s : Set K) := by
      rw [hs]
      trivial
    exact ⟨⟨x, hx⟩, rfl⟩
  let _instK : Fintype K := Fintype.ofFinite K
  let Q : Polynomial K := ∏ a : K, (Polynomial.X - Polynomial.C a)
  let P : Polynomial K := Q + 1
  have hQ_monic : Q.Monic :=
    Polynomial.monic_prod_of_monic Finset.univ _ fun a _ => Polynomial.monic_X_sub_C a
  have hP_deg : P.degree ≠ 0 := by
    intro h0
    let c : K := P.coeff 0
    have hP_C : P = Polynomial.C c := Polynomial.eq_C_of_degree_le_zero h0.le
    have hQ_C : Q = Polynomial.C (c - 1) := by
      have hQP : Q = P - 1 := by simp [P]
      rw [hQP, hP_C, ← map_one Polynomial.C, ← map_sub]
    have hQ0 : Q.eval 0 = 0 := by
      dsimp [Q]
      rw [Polynomial.eval_prod]
      exact Finset.prod_eq_zero (Finset.mem_univ (0 : K)) (by simp)
    have hc0 : c - 1 = 0 := by
      simpa [hQ_C] using hQ0
    have hQ_zero : Q = 0 := by
      rw [hQ_C, hc0, map_zero]
    exact hQ_monic.ne_zero hQ_zero
  obtain ⟨r, hr⟩ := IsAlgClosed.exists_root P hP_deg
  have hQr : Q.eval r = 0 := by
    dsimp [Q]
    rw [Polynomial.eval_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp)
  have hPr : P.eval r = 0 := hr
  have hPr' : Q.eval r + 1 = 0 := by simpa [P] using hPr
  rw [hQr, zero_add] at hPr'
  exact one_ne_zero hPr'
