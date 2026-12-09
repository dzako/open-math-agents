import OMAStatements.S_arxiv_2109_04938

open OMA.S_arxiv_2109_04938

private lemma e_residueAut_neg_one (n : ℕ) (K : Type*) [Field K] [Algebra ℚ K]
    [IsCyclotomicExtension {n.succ} ℚ K] (e : K →ₐ[ℚ] ℂ) (x : K) :
    e (residueAut n K (-1) x) = star (e x) := by
  have h1 : e.comp (residueAut n K (-1)).toAlgHom =
      ((Complex.conjAe.restrictScalars ℚ).toAlgHom.comp e) := by
    have hζ := IsCyclotomicExtension.zeta_spec n.succ ℚ K
    set ζ := IsCyclotomicExtension.zeta n.succ ℚ K
    have hadj : Algebra.adjoin ℚ ({ζ} : Set K) = ⊤ :=
      IsCyclotomicExtension.adjoin_primitive_root_eq_top hζ
    apply AlgHom.ext_of_adjoin_eq_top hadj
    intro y hy
    rcases Set.mem_singleton_iff.mp hy with rfl
    have hζ_pow : ζ ^ n.succ = 1 := hζ.pow_eq_one
    have heζ_pow : (e ζ) ^ n.succ = 1 := by
      rw [← map_pow, hζ_pow, map_one]
    have hnorm : ‖e ζ‖ = 1 := by
      have h1 : ‖e ζ‖ ^ n.succ = 1 := by
        rw [← norm_pow, heζ_pow, norm_one]
      exact (pow_eq_one_iff_of_nonneg (norm_nonneg _) (Nat.succ_ne_zero n)).mp h1
    have hconj : star (e ζ) = (e ζ)⁻¹ := by
      symm
      apply inv_eq_of_mul_eq_one_right
      change e ζ * (starRingEnd ℂ) (e ζ) = 1
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm]
      norm_num
    have hres : residueAut n K (-1) ζ = ζ⁻¹ := by
      have hirr := Polynomial.cyclotomic.irreducible_rat (Nat.succ_pos n)
      have hspec := hζ.autToPow_spec ℚ (residueAut n K (-1))
      have haut : hζ.autToPow ℚ (residueAut n K (-1)) = -1 := by
        change IsCyclotomicExtension.autEquivPow K hirr (residueAut n K (-1)) = -1
        exact (IsCyclotomicExtension.autEquivPow K hirr).apply_symm_apply (-1)
      rw [haut] at hspec
      rw [← hspec]
      rcases eq_or_ne n 0 with rfl | hn
      · have hζ1 : ζ = 1 := by simpa using hζ_pow
        simp [hζ1]
      · have hval : ((-1 : (ZMod n.succ)ˣ) : ZMod n.succ).val = n := by
          haveI : Fact (1 < n.succ) := ⟨Nat.succ_lt_succ (Nat.pos_of_ne_zero hn)⟩
          simp [ZMod.val_neg_one]
        rw [hval]
        exact eq_inv_of_mul_eq_one_left (by rw [← pow_succ, hζ_pow])
    change e (residueAut n K (-1) ζ) = star (e ζ)
    rw [hres, map_inv₀, hconj]
  exact congrArg (fun f => f x) h1

theorem OMA.solution : type_of% @OMA.S_arxiv_2109_04938.main := by
  intro n K G V _ _ _ _ _ _ _ _ ρ e χ hχ
  constructor
  · constructor
    · intro him g
      apply e.injective
      change e (residueAut n K (-1) (χ g)) = e (χ g)
      rw [e_residueAut_neg_one, hχ]
      exact Complex.conj_eq_iff_im.mpr (him g)
    · intro hneg g
      have h1 : e (residueAut n K (-1) (χ g)) = e (χ g) := congrArg e (hneg g)
      rw [e_residueAut_neg_one, hχ] at h1
      exact Complex.conj_eq_iff_im.mp h1
  · constructor
    · intro hneg u hu g
      have hmul : residueAut n K (-u) (χ g) = residueAut n K (-1) (residueAut n K u (χ g)) := by
        rw [← neg_one_mul u, map_mul]
        rfl
      rw [hmul, hu g, hneg g]
    · intro hclosure
      have h1 : (1 : (ZMod n.succ)ˣ) ∈ definingResidues n χ := by
        intro g
        change residueAut n K 1 (χ g) = χ g
        rw [map_one]
        rfl
      exact hclosure 1 h1
