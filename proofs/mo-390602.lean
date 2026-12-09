import OMAStatements.S_mo_390602

/-!
# Proof for `mo-390602`

Using Reynolds averaging `reynolds ρ` over the finite group `G`, we show:
1. `Exponents d n` is finite (bounded entrywise by `n`).
2. `substitute M` satisfies `eval v (substitute M p) = eval (M.mulVec v) p`,
   `substitute (M * N) = (substitute N).comp (substitute M)`, and preserves `totalDegree ≤ n`.
3. `reynolds ρ` maps every `Poly d` of `totalDegree ≤ n` into the `G`-invariant subspace of
   `totalDegree ≤ n`, fixing all `G`-invariant polynomials (identifying pointwise `eval` invariance
   with `substitute (ρ g) p = p` over the infinite field `ℂ`), and any `p` with `totalDegree ≤ n`
   is a linear combination of `monomial e.val 1` (`e : Exponents d n`).
4. Extracting a maximal `ℂ`-linearly independent subset `B` from `Set.range (averagedMonomial ρ)`
   via `exists_linearIndependent` yields a finite basis of the `≤ n` invariant polynomials.
-/

namespace OMA.P_mo_390602

open MvPolynomial
open OMA.S_mo_390602

private lemma finite_exponents (d n : ℕ) : Finite (Exponents d n) := by
  let f : Exponents d n → (Fin d → Fin (n + 1)) := fun e i =>
    ⟨e.1 i, Nat.lt_succ_of_le <| by
      have hmem : e.1 i ≤ e.1.sum fun _ k => k := by
        by_cases hi : i ∈ e.1.support
        · exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) hi
        · rw [Finsupp.notMem_support_iff.mp hi]
          exact Nat.zero_le _
      exact hmem.trans e.2⟩
  refine Finite.of_injective f fun a b hab => ?_
  ext i
  exact congrArg Fin.val (congrFun hab i)

private lemma eval_substitute {d : ℕ} (M : Mat d) (v : Fin d → ℂ) (p : Poly d) :
    eval v (substitute M p) = eval (M.mulVec v) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [substitute]
  | add p q hp hq => simp [map_add, hp, hq]
  | mul_X p i hp =>
    have hX : eval v (substitute M (X i)) = eval (M.mulVec v) (X i) := by
      simp [substitute, Matrix.mulVec, dotProduct]
    simp only [map_mul, hp, hX]

private lemma eq_of_forall_eval {d : ℕ} {p q : Poly d}
    (h : ∀ v : Fin d → ℂ, eval v p = eval v q) : p = q := by
  rw [← sub_eq_zero]
  refine MvPolynomial.funext fun v => ?_
  simp [h v]

private lemma substitute_mul {d : ℕ} (M N : Mat d) (p : Poly d) :
    substitute N (substitute M p) = substitute (M * N) p := by
  refine eq_of_forall_eval fun v => ?_
  rw [eval_substitute, eval_substitute, eval_substitute, Matrix.mulVec_mulVec]

private lemma totalDegree_substitute_le {d : ℕ} (M : Mat d) (p : Poly d) :
    (substitute M p).totalDegree ≤ p.totalDegree := by
  have hrew : substitute M p = ∑ s ∈ p.support, C (p.coeff s) *
      ∏ i ∈ s.support, (∑ j : Fin d, C (M i j) * X j) ^ (s i) := by
    conv_lhs => rw [p.as_sum]
    simp only [substitute, map_sum, aeval_monomial, algebraMap_eq]
    rfl
  rw [hrew]
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun s hs => ?_)
  have hlin : ∀ i : Fin d, (∑ j : Fin d, C (M i j) * X j).totalDegree ≤ 1 := by
    intro i
    refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun j _ => ?_)
    calc
      (C (M i j) * X j).totalDegree ≤ (C (M i j)).totalDegree + (X j).totalDegree :=
        totalDegree_mul _ _
      _ ≤ 0 + 1 := by simp [totalDegree_X]
      _ = 1 := zero_add 1
  calc
    (C (p.coeff s) * ∏ i ∈ s.support, (∑ j : Fin d, C (M i j) * X j) ^ (s i)).totalDegree
        ≤ (C (p.coeff s)).totalDegree +
          (∏ i ∈ s.support, (∑ j : Fin d, C (M i j) * X j) ^ (s i)).totalDegree :=
      totalDegree_mul _ _
    _ = (∏ i ∈ s.support, (∑ j : Fin d, C (M i j) * X j) ^ (s i)).totalDegree := by
      simp
    _ ≤ ∑ i ∈ s.support, ((∑ j : Fin d, C (M i j) * X j) ^ (s i)).totalDegree :=
      totalDegree_finsetProd _ _
    _ ≤ ∑ i ∈ s.support, s i * (∑ j : Fin d, C (M i j) * X j).totalDegree := by
      refine Finset.sum_le_sum fun i _ => totalDegree_pow _ _
    _ ≤ ∑ i ∈ s.support, s i * 1 := by
      refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left _ (hlin i)
    _ = s.sum (fun _ k => k) := by simp [Finsupp.sum]
    _ ≤ p.totalDegree := le_totalDegree hs

private lemma reynolds_apply {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (p : Poly d) :
    reynolds ρ p = ((Fintype.card G : ℂ)⁻¹) • ∑ g : G, substitute (ρ g) p := by
  simp [reynolds]

private lemma totalDegree_reynolds_le {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (p : Poly d) :
    (reynolds ρ p).totalDegree ≤ p.totalDegree := by
  rw [reynolds_apply]
  refine (totalDegree_smul_le _ _).trans ?_
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun g _ => ?_)
  exact totalDegree_substitute_le (ρ g) p

private lemma substitute_reynolds {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (g : G) (p : Poly d) :
    substitute (ρ g) (reynolds ρ p) = reynolds ρ p := by
  rw [reynolds_apply, map_smul, map_sum]
  refine congrArg (fun x => ((Fintype.card G : ℂ)⁻¹) • x) ?_
  calc
    (∑ h : G, substitute (ρ g) (substitute (ρ h) p))
        = ∑ h : G, substitute (ρ h * ρ g) p :=
      Finset.sum_congr rfl fun h _ => substitute_mul (ρ h) (ρ g) p
    _ = ∑ h : G, substitute (ρ (h * g)) p := by
      refine Finset.sum_congr rfl fun h _ => ?_
      rw [← map_mul]
    _ = ∑ h : G, substitute (ρ h) p :=
      Fintype.sum_equiv (Equiv.mulRight g) _ _ fun h => by simp

private lemma nat_nsmul_eq_cast_smul {M : Type*} [AddCommMonoid M] [Module ℂ M]
    (n : ℕ) (m : M) : n • m = (n : ℂ) • m := by
  induction n with
  | zero => simp
  | succ n ih => simp [add_smul, ih]

private lemma reynolds_invariant {G : Type} [Group G] [Fintype G] {d : ℕ}
    (ρ : G →* Mat d) (p : Poly d) (hp : ∀ g : G, substitute (ρ g) p = p) :
    reynolds ρ p = p := by
  rw [reynolds_apply]
  simp_rw [hp]
  rw [Finset.sum_const, Finset.card_univ, nat_nsmul_eq_cast_smul, smul_smul,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr Fintype.card_pos.ne'), one_smul]

theorem solution_proof : type_of% @OMA.S_mo_390602.main := by
  intro G _ _ d n ρ
  have : Finite (Exponents d n) := finite_exponents d n
  let f : Exponents d n → Poly d := averagedMonomial ρ
  obtain ⟨b, hb_sub, hb_span, hb_ind⟩ :=
    exists_linearIndependent ℂ (Set.range f)
  have he_ex : ∀ y : b, ∃ x : Exponents d n, f x = y.1 := fun y => hb_sub y.2
  let e : b → Exponents d n := fun y => Classical.choose (he_ex y)
  have he_spec : ∀ y : b, f (e y) = y.1 := fun y => Classical.choose_spec (he_ex y)
  have he_inj : Function.Injective e := by
    intro y₁ y₂ heq
    apply Subtype.ext
    rw [← he_spec y₁, ← he_spec y₂, heq]
  have : Finite b := Finite.of_injective e he_inj
  refine ⟨b, inferInstance, e, he_inj, ?_, ?_⟩
  · simpa [f, he_spec] using hb_ind
  · intro p
    have hspan_eq : Submodule.span ℂ (Set.range fun y : b => f (e y)) =
        Submodule.span ℂ (Set.range f) := by
      have hrange : Set.range (fun y : b => f (e y)) = b := by
        ext q
        simp only [Set.mem_range]
        constructor
        · rintro ⟨y, rfl⟩
          rw [he_spec y]
          exact y.2
        · intro hq
          exact ⟨⟨q, hq⟩, he_spec ⟨q, hq⟩⟩
      rw [hrange]
      exact hb_span
    rw [hspan_eq]
    constructor
    · intro hp
      refine Submodule.span_induction ?_ ?_ ?_ ?_ hp
      · rintro _ ⟨e₀, rfl⟩
        refine ⟨?_, fun g v => ?_⟩
        · refine (totalDegree_reynolds_le ρ _).trans ?_
          simpa using e₀.2
        · rw [← eval_substitute]
          congr 1
          exact substitute_reynolds ρ g _
      · exact ⟨by simp, fun g v => by simp⟩
      · rintro u v _ _ ⟨hu1, hu2⟩ ⟨hv1, hv2⟩
        refine ⟨(totalDegree_add u v).trans (max_le hu1 hv1), fun g v₀ => ?_⟩
        simp [hu2 g v₀, hv2 g v₀]
      · rintro a u _ ⟨hu1, hu2⟩
        refine ⟨(totalDegree_smul_le a u).trans hu1, fun g v₀ => ?_⟩
        simp [hu2 g v₀]
    · rintro ⟨hdeg, hinv⟩
      have hsub_inv : ∀ g : G, substitute (ρ g) p = p := by
        intro g
        refine eq_of_forall_eval fun v => ?_
        rw [eval_substitute, hinv g v]
      have hreyn : reynolds ρ p = p := reynolds_invariant ρ p hsub_inv
      rw [← hreyn]
      nth_rw 1 [p.as_sum]
      rw [map_sum]
      refine Submodule.sum_mem _ fun m hm => ?_
      have hm_deg : m.sum (fun _ k => k) ≤ n := (le_totalDegree hm).trans hdeg
      let e₀ : Exponents d n := ⟨m, hm_deg⟩
      have hterm : reynolds ρ (monomial m (p.coeff m)) = p.coeff m • f e₀ := by
        have hsm : monomial m (p.coeff m) = p.coeff m • monomial m 1 := by
          simp [smul_monomial]
        rw [hsm, LinearMap.map_smul]
        rfl
      rw [hterm]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨e₀, rfl⟩)

end OMA.P_mo_390602

theorem OMA.solution : type_of% @OMA.S_mo_390602.main :=
  OMA.P_mo_390602.solution_proof
