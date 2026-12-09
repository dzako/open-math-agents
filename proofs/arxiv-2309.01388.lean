import OMAStatements.S_arxiv_2309_01388
import Mathlib

open LaurentPolynomial

theorem arxiv230901388_gen {k : Type*} [Field k] (c c₀ : k) (l r : ℤ) (n : ℕ)
    (hasLimit : c ≠ 0 → 0 ≤ l) (limitValue : c₀ = if l = 0 then c else 0)
    (fixed : c₀ ≠ 0 → r = 0) (hn : (r.natAbs : ℤ) + 1 ≤ n) :
    ∃ p : Polynomial k, Polynomial.toLaurent p = C c * T ((n : ℤ) * l + r) ∧
      p.eval 0 = c₀ := by
  by_cases hc : c = 0
  · refine ⟨0, by simp [hc], ?_⟩
    simp [limitValue, hc]
  · have hl := hasLimit hc
    rcases hl.eq_or_lt with h0 | hpos
    · have hc0 : c₀ = c := by rw [limitValue, if_pos h0.symm]
      have hr : r = 0 := fixed (by rw [hc0]; exact hc)
      refine ⟨Polynomial.C c, ?_, by simp [hc0]⟩
      rw [← h0, hr, mul_zero, add_zero, T_zero, mul_one, Polynomial.toLaurent_C]
    · have hc0 : c₀ = 0 := by rw [limitValue, if_neg hpos.ne']
      have he : 1 ≤ (n : ℤ) * l + r := by
        have h1 : (n : ℤ) ≤ (n : ℤ) * l := le_mul_of_one_le_right (by positivity) hpos
        have h2 : -(r.natAbs : ℤ) ≤ r := by
          have := Int.natAbs_le_self_sq r
          rw [Int.natCast_natAbs]
          exact neg_abs_le r
        linarith
      obtain ⟨e, he'⟩ : ∃ e : ℕ, (n : ℤ) * l + r = e := ⟨((n : ℤ) * l + r).toNat,
        (Int.toNat_of_nonneg (by linarith)).symm⟩
      refine ⟨Polynomial.C c * Polynomial.X ^ e, ?_, ?_⟩
      · rw [Polynomial.toLaurent_C_mul_X_pow, he']
      · have : e ≠ 0 := by
          intro h; rw [h] at he'; push_cast at he'; linarith
        simp [hc0, this]

theorem OMA.solution : type_of% @OMA.S_arxiv_2309_01388.main := by
  intro k A _ _ _ m g l r generates x x₀ orbit weights hasLimit limitValue fixed
  refine ⟨(∑ i, (r i).natAbs) + 1, fun n hn => ?_⟩
  have hgen : ∀ i, ∃ p : Polynomial k, Polynomial.toLaurent p = orbit n (g i) ∧
      p.eval 0 = x₀ (g i) := by
    intro i
    rw [weights]
    apply arxiv230901388_gen _ _ _ _ n (hasLimit i) (limitValue i) (fixed i)
    have : (r i).natAbs ≤ ∑ j, (r j).natAbs :=
      Finset.single_le_sum (f := fun j => (r j).natAbs) (fun _ _ => Nat.zero_le _)
        (Finset.mem_univ i)
    have : (r i).natAbs + 1 ≤ n := by omega
    exact_mod_cast this
  have hinj : Function.Injective (Polynomial.toLaurentAlg : Polynomial k →ₐ[k] k[T;T⁻¹]) :=
    Polynomial.toLaurent_injective
  have hrange : ∀ a, orbit n a ∈ (Polynomial.toLaurentAlg : Polynomial k →ₐ[k] k[T;T⁻¹]).range := by
    have hle : Algebra.adjoin k (Set.range g) ≤
        ((Polynomial.toLaurentAlg : Polynomial k →ₐ[k] k[T;T⁻¹]).range).comap (orbit n) := by
      apply Algebra.adjoin_le
      rintro _ ⟨i, rfl⟩
      obtain ⟨p, hp, -⟩ := hgen i
      exact ⟨p, hp⟩
    rw [generates] at hle
    intro a
    exact hle Algebra.mem_top
  let e := AlgEquiv.ofInjective _ hinj
  let ext : A →ₐ[k] Polynomial k :=
    (e.symm : _ →ₐ[k] Polynomial k).comp ((orbit n).codRestrict _ hrange)
  have hext : ∀ a, Polynomial.toLaurent (ext a) = orbit n a := by
    intro a
    have h := e.apply_symm_apply ⟨orbit n a, hrange a⟩
    have h2 := congrArg Subtype.val h
    simp only [e, AlgEquiv.ofInjective_apply] at h2
    rw [← Polynomial.toLaurentAlg_apply]
    exact h2
  refine ⟨ext, ?_, ?_⟩
  · ext a
    rw [AlgHom.comp_apply, Polynomial.toLaurentAlg_apply, hext]
  · apply AlgHom.ext_of_adjoin_eq_top generates
    rintro _ ⟨i, rfl⟩
    obtain ⟨p, hp, hp0⟩ := hgen i
    have : ext (g i) = p := Polynomial.toLaurent_injective (by rw [hext, hp])
    rw [AlgHom.comp_apply, this, Polynomial.coe_aeval_eq_eval, hp0]
