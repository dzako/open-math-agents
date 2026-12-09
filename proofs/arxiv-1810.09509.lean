import OMAStatements.S_arxiv_1810_09509
import Mathlib

/-!
On a word, `θ_μ` multiplies each letter `x` by `μ`, so `θ_μ (P j i) = μ ^ i • P j i`. Since the
coefficients of `g (μ x)` are `μ ^ i * r_i` and the degree is unchanged, this gives
`μ ^ j • θ_μ (σ_j g) = σ_j (g (μ x))`, hence `θ_μ (I_g) ⊆ I_{g(μx)}` (span induction through the
comap ideal). Applying this with `λ⁻¹` and `θ_{λ⁻¹} ∘ θ_λ = id` gives the reverse inclusion, so
`θ_λ` is an algebra automorphism matching the two ring congruences, and `RingCon.congrₐ` gives
the isomorphism of quotients.
-/

open Polynomial in
theorem OMA.solution : type_of% @OMA.S_arxiv_1810_09509.main := by
  intro k _ g _ _ lam hlam
  have hθ0 : ∀ μ : k, OMA.S_arxiv_1810_09509.theta μ (FreeAlgebra.ι k 0)
      = μ • FreeAlgebra.ι k 0 := by
    intro μ
    simp [OMA.S_arxiv_1810_09509.theta]
  have hθ1 : ∀ μ : k, OMA.S_arxiv_1810_09509.theta μ (FreeAlgebra.ι k 1) = FreeAlgebra.ι k 1 := by
    intro μ
    simp [OMA.S_arxiv_1810_09509.theta]
  have hL : ∀ (μ : k) (L : List (Fin 2)),
      OMA.S_arxiv_1810_09509.theta μ ((L.map (FreeAlgebra.ι k)).prod)
        = μ ^ (L.count 0) • (L.map (FreeAlgebra.ι k)).prod := by
    intro μ L
    induction L with
    | nil => simp
    | cons c L ih =>
      rw [List.map_cons, List.prod_cons, map_mul, ih]
      obtain rfl | rfl : c = 0 ∨ c = 1 := by
        fin_cases c
        · exact Or.inl rfl
        · exact Or.inr rfl
      · rw [hθ0, smul_mul_smul_comm, ← pow_succ', List.count_cons_self]
      · rw [hθ1, mul_smul_comm, List.count_cons_of_ne (by decide)]
  have hθP : ∀ (μ : k) (j i : ℕ), OMA.S_arxiv_1810_09509.theta μ (OMA.S_arxiv_1810_09509.P k j i)
      = μ ^ i • OMA.S_arxiv_1810_09509.P k j i := by
    intro μ j i
    unfold OMA.S_arxiv_1810_09509.P
    rw [map_sum, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun w hw => ?_)
    rw [Finset.mem_filter] at hw
    have h := hL μ (List.ofFn w)
    rw [List.map_ofFn, hw.2] at h
    exact h
  have hdeg : ∀ (h : k[X]) (μ : k), μ ≠ 0 → (h.comp (C μ * X)).natDegree = h.natDegree := by
    intro h μ hμ
    rw [natDegree_comp, natDegree_C_mul_X μ hμ, mul_one]
  have hsig' : ∀ (h : k[X]) (μ : k), μ ≠ 0 → ∀ j : ℕ,
      μ ^ j • OMA.S_arxiv_1810_09509.theta μ (OMA.S_arxiv_1810_09509.sigma h j)
        = OMA.S_arxiv_1810_09509.sigma (h.comp (C μ * X)) j := by
    intro h μ hμ j
    unfold OMA.S_arxiv_1810_09509.sigma
    rw [hdeg h μ hμ, map_sub, map_sum, smul_sub, Finset.smul_sum, map_smul, map_pow, hθ1 μ]
    congr 1
    · refine Finset.sum_congr rfl (fun i hi => ?_)
      rw [Finset.mem_Icc] at hi
      rw [map_smul, hθP μ, smul_smul, smul_smul, comp_C_mul_X_coeff]
      congr 1
      rw [show μ ^ i = μ ^ j * μ ^ (i - j) by rw [← pow_add, Nat.add_sub_cancel' hi.1]]
      ring
    · rw [comp_C_mul_X_coeff, smul_smul]
      congr 1
      ring
  have hsm : ∀ (I : TwoSidedIdeal (FreeAlgebra k (Fin 2))) (c : k) (x : FreeAlgebra k (Fin 2)),
      x ∈ I → c • x ∈ I := by
    intro I c x hx
    rw [Algebra.smul_def]
    exact I.mul_mem_left _ _ hx
  have hgen : ∀ (h : k[X]) (μ : k), μ ≠ 0 → ∀ z ∈ OMA.S_arxiv_1810_09509.Ig h,
      OMA.S_arxiv_1810_09509.theta μ z ∈ OMA.S_arxiv_1810_09509.Ig (h.comp (C μ * X)) := by
    intro h μ hμ z hz
    have hle : OMA.S_arxiv_1810_09509.Ig h ≤ TwoSidedIdeal.comap (OMA.S_arxiv_1810_09509.theta μ)
        (OMA.S_arxiv_1810_09509.Ig (h.comp (C μ * X))) := by
      unfold OMA.S_arxiv_1810_09509.Ig
      rw [TwoSidedIdeal.span_le]
      rintro _ ⟨j, hj, rfl⟩
      have hsig : OMA.S_arxiv_1810_09509.theta μ (OMA.S_arxiv_1810_09509.sigma h j)
          = (μ ^ j)⁻¹ • OMA.S_arxiv_1810_09509.sigma (h.comp (C μ * X)) j := by
        rw [← hsig' h μ hμ j, smul_smul, inv_mul_cancel₀ (pow_ne_zero _ hμ), one_smul]
      rw [SetLike.mem_coe, TwoSidedIdeal.mem_comap, hsig]
      apply hsm
      apply TwoSidedIdeal.subset_span
      exact ⟨j, by rwa [hdeg h μ hμ], rfl⟩
    have hmem := TwoSidedIdeal.le_iff.mp hle hz
    rwa [SetLike.mem_coe, TwoSidedIdeal.mem_comap] at hmem
  have hcompA : ∀ μ ν : k, ν * μ = 1 →
      (OMA.S_arxiv_1810_09509.theta ν).comp (OMA.S_arxiv_1810_09509.theta μ) = AlgHom.id k _ := by
    intro μ ν hνμ
    apply FreeAlgebra.hom_ext
    funext i
    obtain rfl | rfl : i = 0 ∨ i = 1 := by
      fin_cases i
      · exact Or.inl rfl
      · exact Or.inr rfl
    · simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
      rw [hθ0, map_smul, hθ0, smul_smul, mul_comm μ ν, hνμ, one_smul]
    · simp only [Function.comp_apply, AlgHom.comp_apply, AlgHom.id_apply]
      rw [hθ1, hθ1]
  have h1 := hcompA lam lam⁻¹ (inv_mul_cancel₀ hlam)
  have h2 := hcompA lam⁻¹ lam (mul_inv_cancel₀ hlam)
  have hinv1 : ∀ y, OMA.S_arxiv_1810_09509.theta lam⁻¹ (OMA.S_arxiv_1810_09509.theta lam y) = y :=
    fun y => by
      have := AlgHom.congr_fun h1 y
      rwa [AlgHom.comp_apply, AlgHom.id_apply] at this
  have hinv2 : ∀ y, OMA.S_arxiv_1810_09509.theta lam (OMA.S_arxiv_1810_09509.theta lam⁻¹ y) = y :=
    fun y => by
      have := AlgHom.congr_fun h2 y
      rwa [AlgHom.comp_apply, AlgHom.id_apply] at this
  have hpoly : (g.comp (C lam * X)).comp (C lam⁻¹ * X) = g := by
    rw [comp_assoc, mul_comp, C_comp, X_comp, ← mul_assoc, ← C_mul, mul_inv_cancel₀ hlam, C_1,
      one_mul, comp_X]
  have hback : ∀ z, OMA.S_arxiv_1810_09509.theta lam z
      ∈ OMA.S_arxiv_1810_09509.Ig (g.comp (C lam * X)) → z ∈ OMA.S_arxiv_1810_09509.Ig g := by
    intro z hz
    have := hgen _ lam⁻¹ (inv_ne_zero hlam) _ hz
    rwa [hinv1, hpoly] at this
  refine ⟨?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨z, hz, rfl⟩
      exact hgen g lam hlam z hz
    · intro hy
      refine ⟨OMA.S_arxiv_1810_09509.theta lam⁻¹ y, hback _ ?_, hinv2 y⟩
      rw [hinv2]
      exact hy
  · let E := AlgEquiv.ofAlgHom (OMA.S_arxiv_1810_09509.theta lam)
      (OMA.S_arxiv_1810_09509.theta lam⁻¹) h2 h1
    refine ⟨RingCon.congrₐ k E ?_, fun y => rfl⟩
    refine RingCon.ext fun x y => ?_
    rw [RingCon.comap_rel, TwoSidedIdeal.rel_iff, TwoSidedIdeal.rel_iff]
    change x - y ∈ OMA.S_arxiv_1810_09509.Ig g ↔ OMA.S_arxiv_1810_09509.theta lam x
      - OMA.S_arxiv_1810_09509.theta lam y ∈ OMA.S_arxiv_1810_09509.Ig (g.comp (C lam * X))
    rw [← map_sub]
    exact ⟨hgen g lam hlam _, hback _⟩
