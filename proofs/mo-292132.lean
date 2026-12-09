import OMAStatements.S_mo_292132
import Mathlib

open HopfAlgebra Bialgebra
open scoped TensorProduct

private abbrev CounterH : Type := AddMonoidAlgebra ℂ (ZMod 4)

private lemma eq_zero_of_mul_star_eq_zero
    {H : Type} [Ring H] [HopfAlgebra ℂ H] [StarRing H] [StarModule ℂ H]
    {n : ℕ} (b : Module.Basis (Fin n) ℂ H)
    (hcyc : OMA.S_mo_292132.IsCyclic (OMA.S_mo_292132.mulStarConstants b))
    {x : H} (hx : x * star x = 0) : x = 0 := by
  let S : H → H → H → ℂ := fun u v w =>
    ∑ i : Fin n, ∑ j : Fin n, ∑ k : Fin n,
      star (b.repr u i) * star (b.repr v j) * star (b.repr w k) *
        OMA.S_mo_292132.mulStarConstants b i j k
  have hrepr : ∀ u v : H, ∀ k : Fin n,
      b.repr (star (u * v)) k =
        ∑ i : Fin n, ∑ j : Fin n,
          star (b.repr u i) * star (b.repr v j) *
            OMA.S_mo_292132.mulStarConstants b i j k := by
    intro u v k
    conv_lhs => rw [← b.sum_repr u, ← b.sum_repr v]
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm, smul_smul,
      star_sum, star_smul, map_sum, LinearEquiv.map_smul, Finsupp.finsetSum_apply,
      Finsupp.smul_apply, smul_eq_mul, star_mul']
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
    simp only [OMA.S_mo_292132.mulStarConstants]
    ring
  have hS_eval : ∀ u v w : H,
      S u v w = ∑ k : Fin n, star (b.repr w k) * b.repr (star (u * v)) k := by
    intro u v w
    symm
    simp only [S, hrepr u v, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    ring
  have hS_cyc : ∀ u v w : H, S u v w = S v w u := by
    intro u v w
    simp only [S]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hcyc i j k]
    ring
  have hsum : ∑ k : Fin n, star (b.repr x k) * b.repr x k = 0 := by
    have h1 := hS_cyc x (star x) 1
    rw [hS_eval, hS_eval, hx, star_zero, map_zero, mul_one, star_star] at h1
    simpa using h1.symm
  have hre : ∑ k : Fin n, Complex.normSq (b.repr x k) = 0 := by
    have h := congrArg Complex.re hsum
    rw [Complex.re_sum, Complex.zero_re] at h
    refine Eq.trans ?_ h
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.ofReal_re]
  have hzero : ∀ k : Fin n, b.repr x k = 0 := by
    intro k
    have hk := (Finset.sum_eq_zero_iff_of_nonneg fun i _ => Complex.normSq_nonneg (b.repr x i)).mp
      hre k (Finset.mem_univ k)
    exact Complex.normSq_eq_zero.mp hk
  exact b.repr.injective (by ext k; simp [hzero k])

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_292132.main) := by
  intro hmain
  letI : StarRing CounterH :=
    { star := AddMonoidAlgebra.mapRingHom (ZMod 4) (starRingEnd ℂ)
      star_involutive := fun a => by
        apply AddMonoidAlgebra.coeff_injective
        ext m
        simp only [AddMonoidAlgebra.coeff_mapRingHom, starRingEnd_self_apply]
      star_mul := fun a b => by
        rw [map_mul, mul_comm]
      star_add := fun a b => map_add _ a b }
  letI : StarModule ℂ CounterH :=
    { star_smul := fun c a => by
        apply AddMonoidAlgebra.coeff_injective
        ext m
        change (AddMonoidAlgebra.mapRingHom (ZMod 4) (starRingEnd ℂ) (c • a)).coeff m =
          (star c • AddMonoidAlgebra.mapRingHom (ZMod 4) (starRingEnd ℂ) a).coeff m
        simp only [AddMonoidAlgebra.coeff_mapRingHom, AddMonoidAlgebra.coeff_smul_apply,
          smul_eq_mul, map_mul, starRingEnd_apply] }
  have hs : ∀ (m : ZMod 4) (c : ℂ),
      star (AddMonoidAlgebra.single m c : CounterH) =
        AddMonoidAlgebra.single m (star c) := fun m c => by
    change AddMonoidAlgebra.mapRingHom (ZMod 4) (starRingEnd ℂ)
      (AddMonoidAlgebra.single m c) = _
    simp only [AddMonoidAlgebra.mapRingHom_single, starRingEnd_apply]
  have hKac : OMA.S_mo_292132.IsKacAlgebra CounterH := by
    refine ⟨Module.Finite.of_basis (AddMonoidAlgebra.basis (ZMod 4) ℂ), fun a => ?_⟩
    induction a using AddMonoidAlgebra.induction_linear with
    | zero => simp
    | add u v hu hv => rw [star_add, map_add, map_add, star_add, hu, hv]
    | single m c =>
      rw [hs m c]
      change Coalgebra.comul (R := ℂ) (AddMonoidAlgebra.single m (star c)) =
        star (Coalgebra.comul (R := ℂ) (AddMonoidAlgebra.single m c))
      simp only [AddMonoidAlgebra.comul_single, CommSemiring.comul_apply,
        TensorProduct.map_tmul, AddMonoidAlgebra.lsingle_apply, TensorProduct.star_tmul,
        hs, star_one]
  obtain ⟨n, b, hcyc, _⟩ := hmain CounterH hKac
  let g : CounterH := AddMonoidAlgebra.single (1 : ZMod 4) (1 : ℂ)
  let x : CounterH := (1 - g ^ 2) * (1 + Complex.I • g)
  have hg_star : star g = g := by
    simpa [g] using hs (1 : ZMod 4) (1 : ℂ)
  have hg2 : g ^ 2 = AddMonoidAlgebra.single (2 : ZMod 4) (1 : ℂ) := by
    rw [sq, AddMonoidAlgebra.single_mul_single, mul_one]
    exact congrArg (fun m : ZMod 4 => AddMonoidAlgebra.single m (1 : ℂ)) (by decide)
  have hg3 : g ^ 3 = AddMonoidAlgebra.single (3 : ZMod 4) (1 : ℂ) := by
    rw [pow_succ, hg2, AddMonoidAlgebra.single_mul_single, mul_one]
    exact congrArg (fun m : ZMod 4 => AddMonoidAlgebra.single m (1 : ℂ)) (by decide)
  have hg4 : g ^ 4 = 1 := by
    rw [pow_succ, hg3, AddMonoidAlgebra.single_mul_single, mul_one, AddMonoidAlgebra.one_def]
    exact congrArg (fun m : ZMod 4 => AddMonoidAlgebra.single m (1 : ℂ)) (by decide)
  have hx_star : star x = (1 - g ^ 2) * (1 - Complex.I • g) := by
    simp only [x, star_mul', star_neg, star_add, star_one, star_pow, star_smul, hg_star,
      Complex.star_def, Complex.conj_I, neg_smul, sub_eq_add_neg]
  have hx_mul : x * star x = 0 := by
    rw [hx_star]
    have hmid : (1 + Complex.I • g) * (1 - Complex.I • g) = 1 + g ^ 2 := by
      calc (1 + Complex.I • g) * (1 - Complex.I • g)
          = 1 - (Complex.I • g) * (Complex.I • g) := by ring
        _ = 1 - (Complex.I * Complex.I) • (g * g) := by
            rw [smul_mul_assoc, mul_smul_comm, smul_smul]
        _ = 1 + g ^ 2 := by
            rw [Complex.I_mul_I, neg_one_smul, sub_neg_eq_add, ← sq]
    calc (1 - g ^ 2) * (1 + Complex.I • g) * ((1 - g ^ 2) * (1 - Complex.I • g))
        = (1 - g ^ 2) * ((1 - g ^ 2) * ((1 + Complex.I • g) * (1 - Complex.I • g))) := by ring
      _ = (1 - g ^ 2) * ((1 - g ^ 2) * (1 + g ^ 2)) := by rw [hmid]
      _ = (1 - g ^ 2) * (1 - g ^ 4) := by ring
      _ = 0 := by rw [hg4, sub_self, mul_zero]
  have hx_exp : x = 1 + Complex.I • g - g ^ 2 - Complex.I • g ^ 3 := by
    dsimp only [x]
    calc (1 - g ^ 2) * (1 + Complex.I • g)
        = 1 + Complex.I • g - g ^ 2 - g ^ 2 * (Complex.I • g) := by ring
      _ = 1 + Complex.I • g - g ^ 2 - Complex.I • g ^ 3 := by
          rw [mul_smul_comm, ← pow_succ]
  have hx_ne : x ≠ 0 := by
    intro h0
    have hc := congrArg (fun a : CounterH => a.coeff (0 : ZMod 4)) h0
    have h10 : (1 : ZMod 4) ≠ 0 := by decide
    have h20 : (2 : ZMod 4) ≠ 0 := by decide
    have h30 : (3 : ZMod 4) ≠ 0 := by decide
    rw [hx_exp, hg2, hg3] at hc
    simp only [AddMonoidAlgebra.coeff_sub, AddMonoidAlgebra.coeff_add,
      AddMonoidAlgebra.coeff_smul, AddMonoidAlgebra.coeff_zero,
      Finsupp.sub_apply, Finsupp.add_apply, Finsupp.smul_apply, Finsupp.zero_apply,
      AddMonoidAlgebra.coeff_one_zero, AddMonoidAlgebra.coeff_single,
      Finsupp.single_apply, g, if_neg h10, if_neg h20, if_neg h30,
      smul_zero, add_zero, sub_zero] at hc
    exact one_ne_zero hc
  exact hx_ne (eq_zero_of_mul_star_eq_zero b hcyc hx_mul)
