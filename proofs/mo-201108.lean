import OMAStatements.S_mo_201108

/-!
# Disproof of the lattice-invariant entire curve conjecture at n = 1 (`mo-201108`)

At `n = 1`, `ℂ¹ / (ℤ + i ℤ)` is an elliptic curve (hence an abelian variety, witnessed by
the `1 × 1` identity Hermitian form), and any surjective entire function `ℂ → ℂ¹` is
automatically invariant under translation by every element of the lattice. Taking `f z = z^2`
gives an explicit non-affine counterexample.
-/

namespace OMA.P_mo_201108

open scoped ComplexOrder

private def latticeGens : Fin (2 * 1) → (Fin 1 → ℂ) :=
  fun k _ => if k = 0 then 1 else Complex.I

private lemma latticeGens_linearIndependent : LinearIndependent ℝ latticeGens := by
  rw [Fintype.linearIndependent_iff]
  intro g hg
  have h0 : (∑ k : Fin (2 * 1), g k • latticeGens k) 0 = 0 := congrFun hg 0
  rw [Finset.sum_apply, Fin.sum_univ_two] at h0
  simp only [Pi.smul_apply, latticeGens, ↓reduceIte, Fin.isValue, one_ne_zero,
    Complex.real_smul, mul_one] at h0
  have hre : g 0 = 0 := by
    have := congrArg Complex.re h0
    simpa using this
  have him : g 1 = 0 := by
    have := congrArg Complex.im h0
    simpa using this
  intro k
  fin_cases k
  · exact hre
  · exact him

private lemma span_coords_int :
    ∀ ℓ ∈ Submodule.span ℤ (Set.range latticeGens),
      ∃ a b : ℤ, (ℓ 0).re = a ∧ (ℓ 0).im = b := by
  intro ℓ hℓ
  induction hℓ using Submodule.span_induction with
  | mem x hx =>
    rcases hx with ⟨k, rfl⟩
    fin_cases k
    · exact ⟨1, 0, by simp [latticeGens]⟩
    · exact ⟨0, 1, by simp [latticeGens]⟩
  | zero =>
    exact ⟨0, 0, by simp⟩
  | add x y _ _ hx hy =>
    rcases hx with ⟨a₁, b₁, hxre, hxim⟩
    rcases hy with ⟨a₂, b₂, hyre, hyim⟩
    refine ⟨a₁ + a₂, b₁ + b₂, ?_, ?_⟩
    · simp [hxre, hyre]
    · simp [hxim, hyim]
  | smul c x _ hx =>
    rcases hx with ⟨a, b, hxre, hxim⟩
    refine ⟨c * a, c * b, ?_, ?_⟩
    · simp [hxre]
    · simp [hxim]

private lemma one_posDef : (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef := by
  refine ⟨Matrix.isHermitian_one, ?_⟩
  intro x hx
  have hx0 : x 0 ≠ 0 :=
    fun h => hx (Finsupp.ext fun i => (congrArg x (Subsingleton.elim i 0)).trans h)
  have hsupp : x.support = {0} := by
    ext i
    simp [Finsupp.mem_support_iff, Subsingleton.elim i 0, hx0]
  have hdot : (x.sum fun i xi => x.sum fun j xj =>
      star xi * (1 : Matrix (Fin 1) (Fin 1) ℂ) i j * xj) = star (x 0) * x 0 := by
    simp [Finsupp.sum, hsupp]
  rw [hdot, Complex.lt_def]
  constructor
  · have hre : (star (x 0) * x 0).re = (x 0).re ^ 2 + (x 0).im ^ 2 := by
      simp [sq]
    rw [hre, Complex.zero_re]
    by_contra hle
    push Not at hle
    have hre0 : (x 0).re = 0 := by nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]
    have him0 : (x 0).im = 0 := by nlinarith [sq_nonneg (x 0).re, sq_nonneg (x 0).im]
    exact hx0 (Complex.ext hre0 him0)
  · simp [Complex.mul_im]
    ring

private lemma solve_disproof :
    ¬ (∀ n : ℕ, 1 ≤ n →
      ∀ f : ℂ → (Fin n → ℂ), Differentiable ℂ f →
      ∀ v : Fin (2 * n) → (Fin n → ℂ), LinearIndependent ℝ v →
      (∃ M : Matrix (Fin n) (Fin n) ℂ, M.PosDef ∧
        ∀ ℓ ∈ Submodule.span ℤ (Set.range v), ∀ ℓ' ∈ Submodule.span ℤ (Set.range v),
          ∃ m : ℤ, (dotProduct (star ℓ) (M.mulVec ℓ')).im = m) →
      (∀ ℓ ∈ Submodule.span ℤ (Set.range v),
        (fun x => x + ℓ) '' Set.range f = Set.range f) →
      ∃ a b : Fin n → ℂ, ∀ z : ℂ, f z = z • a + b) := by
  intro hmain
  let f : ℂ → (Fin 1 → ℂ) := fun z _ => z ^ 2
  have hf_diff : Differentiable ℂ f := by
    rw [differentiable_pi]
    intro _
    exact differentiable_id.pow 2
  have hM : ∃ M : Matrix (Fin 1) (Fin 1) ℂ, M.PosDef ∧
      ∀ ℓ ∈ Submodule.span ℤ (Set.range latticeGens),
        ∀ ℓ' ∈ Submodule.span ℤ (Set.range latticeGens),
          ∃ m : ℤ, (dotProduct (star ℓ) (M.mulVec ℓ')).im = m := by
    refine ⟨1, one_posDef, ?_⟩
    intro ℓ hℓ ℓ' hℓ'
    rcases span_coords_int ℓ hℓ with ⟨a₁, b₁, hre₁, him₁⟩
    rcases span_coords_int ℓ' hℓ' with ⟨a₂, b₂, hre₂, him₂⟩
    refine ⟨a₁ * b₂ - b₁ * a₂, ?_⟩
    simp only [Matrix.one_mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
      Finset.sum_singleton, Pi.star_apply, Complex.star_def, Complex.mul_im,
      Complex.conj_re, Complex.conj_im, hre₁, him₁, hre₂, him₂]
    push_cast
    ring
  have hsurj : Function.Surjective f := by
    intro y
    by_cases hy : y 0 = 0
    · refine ⟨0, funext fun i => ?_⟩
      fin_cases i
      simp [f, hy]
    · refine ⟨Complex.exp (Complex.log (y 0) / 2), funext fun i => ?_⟩
      fin_cases i
      change Complex.exp (Complex.log (y 0) / 2) ^ 2 = y 0
      rw [← Complex.exp_nat_mul]
      have harg : (2 : ℕ) * (Complex.log (y 0) / 2) = Complex.log (y 0) := by
        push_cast
        ring
      rw [harg, Complex.exp_log hy]
  have hrange : Set.range f = Set.univ := Set.range_eq_univ.mpr hsurj
  have hinv : ∀ ℓ ∈ Submodule.span ℤ (Set.range latticeGens),
      (fun x => x + ℓ) '' Set.range f = Set.range f := by
    intro ℓ _
    rw [hrange]
    ext y
    simp only [Set.mem_image, Set.mem_univ, true_and, iff_true]
    exact ⟨y - ℓ, sub_add_cancel y ℓ⟩
  rcases hmain 1 le_rfl f hf_diff latticeGens latticeGens_linearIndependent hM hinv with
    ⟨a, b, hab⟩
  have h0 : (0 : ℂ) = b 0 := by simpa [f] using congrFun (hab 0) 0
  have h1 : (1 : ℂ) = a 0 + b 0 := by simpa [f] using congrFun (hab 1) 0
  have hm1 : (1 : ℂ) = -a 0 + b 0 := by simpa [f] using congrFun (hab (-1)) 0
  have hcontra : (2 : ℂ) = 0 := by
    calc (2 : ℂ) = (1 : ℂ) + (1 : ℂ) := by norm_num
      _ = (a 0 + b 0) + (-a 0 + b 0) := by rw [← h1, ← hm1]
      _ = 2 * b 0 := by ring
      _ = 0 := by rw [← h0]; ring
  norm_num at hcontra

end OMA.P_mo_201108

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_201108.main) :=
  OMA.P_mo_201108.solve_disproof
