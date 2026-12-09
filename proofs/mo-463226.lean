import OMAStatements.S_mo_463226

/-!
# Proof of MathOverflow 463226

We refute the finite-index property of `Out(F_k) × Out(ℤ^a)` inside `Out(F_k × ℤ^a)` for
all `k ≥ 1` and `a ≥ 1`.

Using the shear automorphism `τ(g, z) = (g, z · ψ(g))`, where `ψ : F_k →* ℤ^a` maps every free
generator to `(1, …, 1)`, we show `τ^m(g, z) = (g, z · ψ(g)^m)`. Every inner automorphism of
`F_k × ℤ^a` acts by conjugation and hence fixes `(x, 1)` in the second factor, and every product
automorphism `α × β` likewise maps `(x, 1)` to `(α(x), 1)`. Thus no positive power of `τ` lies in
`Out(F_k) × Out(ℤ^a)` modulo inner automorphisms, whereas a finite-index subgroup must contain
some positive power `τ^m`.
-/

namespace OMA.S_mo_463226_proof

open OMA.S_mo_463226

/-- Normal subgroup of all inner automorphisms `MulAut.conj c` of a group `X`. -/
private def innerRange (X : Type) [Group X] : Subgroup (MulAut X) where
  carrier := Set.range (MulAut.conj : X → MulAut X)
  one_mem' := ⟨1, by ext x; simp⟩
  mul_mem' := by
    rintro _ _ ⟨a, rfl⟩ ⟨b, rfl⟩
    exact ⟨a * b, by ext x; simp [mul_assoc]⟩
  inv_mem' := by
    rintro _ ⟨a, rfl⟩
    exact ⟨a⁻¹, by ext x; simp⟩

private instance innerRange_normal (X : Type) [Group X] : (innerRange X).Normal where
  conj_mem := by
    rintro _ ⟨a, rfl⟩ σ
    refine ⟨σ a, ?_⟩
    ext x
    change MulAut.conj (σ a) x = σ (MulAut.conj a (σ⁻¹ x))
    simp [mul_assoc]

private lemma inn_le_innerRange (X : Type) [Group X] : Inn X ≤ innerRange X :=
  Subgroup.normalClosure_le_normal (fun _ h => h)

/-- Shear automorphism `(g, z) ↦ (g, z * ψ g)` for a homomorphism `ψ : F →* Z` into an abelian
group `Z`. -/
private def shearAut {F Z : Type} [Group F] [CommGroup Z] (ψ : F →* Z) : MulAut (F × Z) where
  toFun p := (p.1, p.2 * ψ p.1)
  invFun p := (p.1, p.2 * (ψ p.1)⁻¹)
  left_inv p := by ext <;> simp [mul_assoc]
  right_inv p := by ext <;> simp [mul_assoc]
  map_mul' p q := by
    ext
    · rfl
    · simp [mul_comm, mul_left_comm, mul_assoc]

private lemma shearAut_pow {F Z : Type} [Group F] [CommGroup Z] (ψ : F →* Z) (m : ℕ) (g : F)
    (z : Z) : (shearAut ψ ^ m) (g, z) = (g, z * ψ g ^ m) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ']
    change shearAut ψ ((shearAut ψ ^ m) (g, z)) = _
    rw [ih]
    simp [shearAut, pow_succ, mul_assoc]

private lemma main_proof : type_of% @OMA.S_mo_463226.main := by
  intro k a hk ha hfi
  let F := FreeGroup (Fin k)
  let Z := Multiplicative (Fin a → ℤ)
  let i0 : Fin k := ⟨0, hk⟩
  let j0 : Fin a := ⟨0, ha⟩
  let e0 : Z := Multiplicative.ofAdd (fun _ : Fin a => (1 : ℤ))
  let ψ : F →* Z := FreeGroup.lift (fun _ : Fin k => e0)
  let τ : MulAut (F × Z) := shearAut ψ
  let qτ : Out (F × Z) := QuotientGroup.mk' (Inn (F × Z)) τ
  have hcard : (outProd F Z).index ≠ 0 := @Subgroup.FiniteIndex.index_ne_zero _ _ _ hfi
  have : Finite (Out (F × Z) ⧸ outProd F Z) := by
    by_contra hinf
    rw [not_finite_iff_infinite] at hinf
    exact hcard (by rw [Subgroup.index_eq_card]; exact Nat.card_eq_zero_of_infinite)
  obtain ⟨i, j, hij, hEq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun n : ℕ => (QuotientGroup.mk (qτ ^ n) :
      Out (F × Z) ⧸ outProd F Z))
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm hEq.symm (lt_of_le_of_ne (not_lt.mp hlt) hij.symm)
  let m : ℕ := j - i
  have hm : 0 < m := Nat.sub_pos_of_lt hlt
  have hpow_mem : qτ ^ m ∈ outProd F Z := by
    have hq : (qτ ^ i)⁻¹ * qτ ^ j ∈ outProd F Z := QuotientGroup.eq.mp hEq
    have hmul : qτ ^ i * qτ ^ m = qτ ^ j := by
      rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rwa [← hmul, inv_mul_cancel_left] at hq
  have hmap : QuotientGroup.mk' (Inn (F × Z)) (τ ^ m) ∈ outProd F Z := by
    simpa [qτ, map_pow] using hpow_mem
  rcases Subgroup.mem_map.mp hmap with ⟨pAut, hpRange, hpEq⟩
  rcases hpRange with ⟨⟨α, β⟩, rfl⟩
  have hinn : (prodAut F Z (α, β))⁻¹ * τ ^ m ∈ Inn (F × Z) :=
    QuotientGroup.eq.mp hpEq
  rcases inn_le_innerRange (F × Z) hinn with ⟨c, hc⟩
  have hτ_eq : τ ^ m = prodAut F Z (α, β) * MulAut.conj c := by
    rw [hc]
    exact (mul_inv_cancel_left _ _).symm
  let g0 : F := FreeGroup.of i0
  have hψ : ψ g0 = e0 := congrFun (FreeGroup.lift.symm_apply_apply (fun _ : Fin k => e0)) i0
  have hLHS : ((τ ^ m) (g0, (1 : Z))).2 = e0 ^ m := by
    rw [shearAut_pow, hψ]
    simp
  have hRHS : ((prodAut F Z (α, β) * MulAut.conj c) (g0, (1 : Z))).2 = (1 : Z) := by
    simp [prodAut, MulEquiv.prodCongr]
  have heq_e0 : e0 ^ m = (1 : Z) := by
    rw [← hLHS, hτ_eq, hRHS]
  have hadd : ∀ n : ℕ, (Multiplicative.toAdd (e0 ^ n)) j0 = (n : ℤ) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, toAdd_mul, Pi.add_apply, ih]
      simp [e0, j0]
  have hz : (m : ℤ) = 0 := by
    have h0 := congrArg (fun x : Z => (Multiplicative.toAdd x) j0) heq_e0
    rw [hadd m] at h0
    simpa using h0
  omega

end OMA.S_mo_463226_proof

open OMA.S_mo_463226_proof in
theorem OMA.solution : type_of% @OMA.S_mo_463226.main := main_proof
