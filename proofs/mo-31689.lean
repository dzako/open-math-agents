import OMAStatements.S_mo_31689

-- Adapted from the Apache-2.0 open batch PR #187917 by xor2k.

open OMA.S_mo_31689
open nonZeroDivisors
open scoped Pointwise

namespace OMA.Mo31689Proof

set_option maxHeartbeats 1000000 in
lemma mul_div_eq_of_quotients
    {R K : Type*} [CommRing R] [IsDomain R] [Field K] [Algebra R K]
    [IsFractionRing R K] (I J : FractionalIdeal R⁰ K) (hI : I ≠ 0)
    (h : ∀ a : R, a ≠ 0 →
      Nonempty ((↥(I : Submodule R K) ⧸
          (Ideal.span {a} • ⊤ : Submodule R ↥(I : Submodule R K))) ≃ₗ[R]
        (↥(J : Submodule R K) ⧸
          (Ideal.span {a} • ⊤ : Submodule R ↥(J : Submodule R K))))) :
    I * (J / I) = J := by
  obtain ⟨c, hc, hcx⟩ := FractionalIdeal.exists_ne_zero_mem_isInteger hI
  obtain ⟨d, hd, hden⟩ := I.isFractional
  let a : R := c * d
  have ha : a ≠ 0 := mul_ne_zero hc (mem_nonZeroDivisors_iff_ne_zero.mp hd)
  have haK : algebraMap R K a ≠ 0 :=
    fun hzero => ha (IsFractionRing.to_map_eq_zero_iff.mp hzero)
  let x : ↥(I : Submodule R K) := ⟨algebraMap R K c, hcx⟩
  have hx : (x : K) ≠ 0 := by
    change algebraMap R K c ≠ 0
    exact fun hzero => hc (IsFractionRing.to_map_eq_zero_iff.mp hzero)
  have hrel (i : ↥(I : Submodule R K)) :
      ∃ r : R, algebraMap R K a * (i : K) = algebraMap R K r * (x : K) := by
    obtain ⟨r, hr⟩ := hden (i : K) i.property
    change algebraMap R K r = d • (i : K) at hr
    rw [Algebra.smul_def] at hr
    refine ⟨r, ?_⟩
    change algebraMap R K (c * d) * (i : K) =
      algebraMap R K r * algebraMap R K c
    rw [map_mul, hr]
    ring
  have hcancel (v : K) : (x : K) * (v / (x : K)) = v := by
    rw [mul_comm, div_mul_cancel₀ _ hx]
  have hmul (i : ↥(I : Submodule R K)) (r : R)
      (hr : algebraMap R K a * (i : K) = algebraMap R K r * (x : K)) (v : K) :
      algebraMap R K a * ((i : K) * (v / (x : K))) = algebraMap R K r * v := by
    rw [← mul_assoc, hr, mul_assoc, hcancel]

  let P : Submodule R ↥(I : Submodule R K) := Ideal.span {a * a} • ⊤
  let Q : Submodule R ↥(J : Submodule R K) := Ideal.span {a * a} • ⊤
  have he : Nonempty ((↥(I : Submodule R K) ⧸ P) ≃ₗ[R]
      (↥(J : Submodule R K) ⧸ Q)) := h (a * a) (mul_ne_zero ha ha)
  obtain ⟨e⟩ := he
  let f : ↥(I : Submodule R K) →ₗ[R] (↥(J : Submodule R K) ⧸ Q) :=
    e.toLinearMap.comp P.mkQ
  have hf : Function.Surjective f := e.surjective.comp P.mkQ_surjective
  obtain ⟨j, hj⟩ := Q.mkQ_surjective (f x)
  let t : K := (j : K) / (x : K)
  have hrep (i : ↥(I : Submodule R K)) (y : ↥(J : Submodule R K))
      (hy : Q.mkQ y = f i) :
      ∃ z : ↥(J : Submodule R K),
        (y : K) = (i : K) * t + algebraMap R K a * (z : K) := by
    obtain ⟨r, hr⟩ := hrel i
    have hri : a • i = r • x := by
      apply Subtype.ext
      change a • (i : K) = r • (x : K)
      simpa only [Algebra.smul_def] using hr
    have hq : Q.mkQ (a • y) = Q.mkQ (r • j) := by
      calc
        Q.mkQ (a • y) = a • f i := by rw [map_smul, hy]
        _ = f (a • i) := (map_smul f a i).symm
        _ = f (r • x) := congrArg (fun u => f u) hri
        _ = Q.mkQ (r • j) := by simp only [map_smul, hj]
    have hdiff : a • y - r • j ∈ Q := by
      apply (Submodule.Quotient.eq Q).mp
      simpa only [Submodule.mkQ_apply] using hq
    change a • y - r • j ∈
      (Ideal.span {a * a} • ⊤ : Submodule R ↥(J : Submodule R K)) at hdiff
    rw [Submodule.ideal_span_singleton_smul] at hdiff
    obtain ⟨z, _, hz⟩ :=
      (Submodule.mem_smul_pointwise_iff_exists (a • y - r • j) (a * a)
        (⊤ : Submodule R ↥(J : Submodule R K))).mp hdiff
    have hzK := congrArg (fun u : ↥(J : Submodule R K) => (u : K)) hz
    change (a * a) • (z : K) = a • (y : K) - r • (j : K) at hzK
    simp only [Algebra.smul_def, map_mul] at hzK
    have htK : algebraMap R K a * ((i : K) * t) = algebraMap R K r * (j : K) :=
      hmul i r hr (j : K)
    refine ⟨z, mul_left_cancel₀ haK ?_⟩
    rw [mul_add, htK]
    linear_combination -hzK

  have hDiv {v : K} : v ∈ J / I ↔ ∀ w ∈ I, v * w ∈ J := by
    first
    | exact FractionalIdeal.mem_div_iff_of_ne_zero hI
    | exact FractionalIdeal.mem_div_iff_of_nonzero hI
  have ht : t ∈ J / I := by
    apply hDiv.mpr
    intro w hw
    let i : ↥(I : Submodule R K) := ⟨w, hw⟩
    obtain ⟨y, hy⟩ := Q.mkQ_surjective (f i)
    obtain ⟨z, hz⟩ := hrep i y hy
    have hval : t * (i : K) = (y : K) - algebraMap R K a * (z : K) := by
      linear_combination -hz
    change t * (i : K) ∈ (J : Submodule R K)
    rw [hval, ← Algebra.smul_def]
    exact (J : Submodule R K).sub_mem y.property
      ((J : Submodule R K).smul_mem a z.property)
  have herr (z : ↥(J : Submodule R K)) :
      algebraMap R K a * (z : K) ∈ I * (J / I) := by
    let v : K := algebraMap R K a * ((z : K) / (x : K))
    have hv : v ∈ J / I := by
      apply hDiv.mpr
      intro w hw
      let i : ↥(I : Submodule R K) := ⟨w, hw⟩
      obtain ⟨r, hr⟩ := hrel i
      have hval : v * (i : K) = algebraMap R K r * (z : K) := by
        calc
          v * (i : K) = algebraMap R K a * ((i : K) * ((z : K) / (x : K))) := by
            dsimp only [v]
            ring
          _ = _ := hmul i r hr (z : K)
      change v * (i : K) ∈ (J : Submodule R K)
      rw [hval, ← Algebra.smul_def]
      exact (J : Submodule R K).smul_mem r z.property
    have hval : (x : K) * v = algebraMap R K a * (z : K) := by
      calc
        (x : K) * v = algebraMap R K a * ((x : K) * ((z : K) / (x : K))) := by
          dsimp only [v]
          ring
        _ = _ := by rw [hcancel]
    rw [← hval]
    exact FractionalIdeal.mul_mem_mul x.property hv

  refine le_antisymm (FractionalIdeal.mul_le.mpr ?_) ?_
  · intro i hi v hv
    simpa only [mul_comm i v] using hDiv.mp hv i hi
  · intro w hw
    let y : ↥(J : Submodule R K) := ⟨w, hw⟩
    obtain ⟨i, hi⟩ := hf (Q.mkQ y)
    obtain ⟨z, hz⟩ := hrep i y hi.symm
    change (y : K) ∈ (↑(I * (J / I)) : Submodule R K)
    rw [hz]
    exact (↑(I * (J / I)) : Submodule R K).add_mem
      (FractionalIdeal.mul_mem_mul i.property ht) (herr z)

end OMA.Mo31689Proof

theorem OMA.solution : type_of% @OMA.S_mo_31689.main := by
  intro R K _ _ _ _ _ _ _ I J hI hJ h
  refine ⟨J / I, I / J, OMA.Mo31689Proof.mul_div_eq_of_quotients I J hI h, ?_⟩
  apply OMA.Mo31689Proof.mul_div_eq_of_quotients J I hJ
  intro a ha
  obtain ⟨e⟩ := h a ha
  exact ⟨e.symm⟩
