import OMAReductions.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2
-- Credit: @Oceanswave

/-!
Using the moment-curve family of linear functionals `L t v = v 0 + t * v 1 + t ^ 2 * v 2`,
each nonzero vector `v : Fin 3 → ℝ` defines a nonzero quadratic polynomial `P v` with finitely
many roots. Choosing `a : ℝ` outside all roots of `P v` (`v ∈ V`) gives `g := L a` nonvanishing
on `V`. Then for distinct `u, v ∈ V`, pairwise non-collinearity ensures `g v • u - g u • v ≠ 0`,
so choosing `b : ℝ` outside all roots of `P (g v • u - g u • v)` gives `f := L b` for which
`v ↦ f v / g v` is injective on `V`.
-/

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R5_H2_R1_H1_R2.H1 := by
  classical
  intro V hV0 hVind
  let L : ℝ → ((Fin 3 → ℝ) →ₗ[ℝ] ℝ) := fun t =>
    { toFun := fun v => v 0 + t * v 1 + t ^ 2 * v 2
      map_add' := fun u v => by simp only [Pi.add_apply]; ring
      map_smul' := fun c v => by simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply]; ring }
  let P : (Fin 3 → ℝ) → Polynomial ℝ := fun v =>
    Polynomial.C (v 0) + Polynomial.C (v 1) * Polynomial.X +
      Polynomial.C (v 2) * Polynomial.X ^ 2
  have hP_eval : ∀ (v : Fin 3 → ℝ) (t : ℝ), (P v).eval t = L t v := by
    intro v t
    simp only [P, L, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_add, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_pow]
    ring
  have hP_ne : ∀ v : Fin 3 → ℝ, v ≠ 0 → P v ≠ 0 := by
    intro v hv h0
    apply hv
    funext i
    have hc : ∀ n : ℕ, (P v).coeff n = 0 := fun n => by rw [h0, Polynomial.coeff_zero]
    fin_cases i
    · have h := hc 0
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at h
      norm_num at h
      change v 0 = 0
      linarith
    · have h := hc 1
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at h
      norm_num at h
      change v 1 = 0
      linarith
    · have h := hc 2
      simp only [P, Polynomial.coeff_add, Polynomial.coeff_C, Polynomial.coeff_C_mul,
        Polynomial.coeff_X, Polynomial.coeff_X_pow] at h
      norm_num at h
      change v 2 = 0
      linarith
  let badG : Finset ℝ := V.biUnion (fun v => (P v).roots.toFinset)
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset badG
  have hg : ∀ v ∈ V, L a v ≠ 0 := by
    intro v hv hzero
    apply ha
    refine Finset.mem_biUnion.mpr ⟨v, hv, ?_⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne v (hV0 v hv)), Polynomial.IsRoot.def,
      hP_eval]
    exact hzero
  let W : (Fin 3 → ℝ) × (Fin 3 → ℝ) → (Fin 3 → ℝ) := fun p => L a p.2 • p.1 - L a p.1 • p.2
  have hW_ne : ∀ p ∈ V.offDiag, W p ≠ 0 := by
    intro p hp hzero
    obtain ⟨hu, hv, huv⟩ := Finset.mem_offDiag.mp hp
    have hgv : L a p.2 ≠ 0 := hg p.2 hv
    have heq : L a p.2 • p.1 = L a p.1 • p.2 := sub_eq_zero.mp hzero
    have hsmul : p.1 = (L a p.1 / L a p.2) • p.2 := by
      calc
        p.1 = (L a p.2)⁻¹ • (L a p.2 • p.1) := by rw [inv_smul_smul₀ hgv]
        _ = (L a p.2)⁻¹ • (L a p.1 • p.2) := by rw [heq]
        _ = (L a p.1 / L a p.2) • p.2 := by rw [smul_smul, mul_comm, ← div_eq_mul_inv]
    exact hVind p.1 hu p.2 hv huv (L a p.1 / L a p.2) hsmul
  let badF : Finset ℝ := V.offDiag.biUnion (fun p => (P (W p)).roots.toFinset)
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset badF
  refine ⟨L b, L a, hg, ?_⟩
  intro u hu v hv hdiv
  by_contra huv
  have huV : u ∈ V := Finset.mem_coe.mp hu
  have hvV : v ∈ V := Finset.mem_coe.mp hv
  have hp : (u, v) ∈ V.offDiag := Finset.mem_offDiag.mpr ⟨huV, hvV, huv⟩
  have hgu : L a u ≠ 0 := hg u huV
  have hgv : L a v ≠ 0 := hg v hvV
  have hcross : L b u * L a v = L b v * L a u := (div_eq_div_iff hgu hgv).mp hdiv
  have hWzero : L b (W (u, v)) = 0 := by
    simp only [W, map_sub, map_smul, smul_eq_mul]
    linear_combination hcross
  apply hb
  refine Finset.mem_biUnion.mpr ⟨(u, v), hp, ?_⟩
  rw [Multiset.mem_toFinset, Polynomial.mem_roots (hP_ne (W (u, v)) (hW_ne (u, v) hp)),
    Polynomial.IsRoot.def, hP_eval]
  exact hWzero
