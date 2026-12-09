import OMAStatements.S_arxiv_2303_06462
import Mathlib

open OMA.S_arxiv_2303_06462 CliffordAlgebra

lemma OMA.S2303b.left {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {Q : QuadraticForm R M} (e : Module.Dual R M) (c : M) (hc : e c = 0)
    (x : CliffordAlgebra Q) : contractLeft e (x * ι Q c) = contractLeft e x * ι Q c := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [contractLeft_algebraMap_mul, contractLeft_ι, hc, map_zero, mul_zero, contractLeft_algebraMap,
      zero_mul]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, add_mul]
  | ι_mul x m hx =>
    rw [mul_assoc, contractLeft_ι_mul, contractLeft_ι_mul, hx, sub_mul, smul_mul_assoc, mul_assoc]

lemma OMA.S2303b.right {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    {Q : QuadraticForm R M} (e : Module.Dual R M) (c : M) (hc : e c = 0)
    (x : CliffordAlgebra Q) : contractRight (ι Q c * x) e = ι Q c * contractRight x e := by
  induction x using CliffordAlgebra.right_induction with
  | algebraMap r =>
    rw [contractRight_mul_algebraMap, contractRight_ι, hc, map_zero, zero_mul, contractRight_algebraMap,
      mul_zero]
  | add x y hx hy => rw [mul_add, map_add, LinearMap.add_apply, hx, hy, map_add, LinearMap.add_apply, mul_add]
  | mul_ι x m hx =>
    rw [← mul_assoc, contractRight_mul_ι, contractRight_mul_ι, hx, mul_sub, mul_smul_comm, mul_assoc]


section
variable {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] {Q : QuadraticForm R M}

lemma OMA.S2303b.cl_involute (d : Module.Dual R M) (x : CliffordAlgebra Q) :
    contractLeft d (involute x) = -involute (contractLeft d x) := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => simp [contractLeft_algebraMap]
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add, map_add, neg_add]
  | ι_mul x m hx =>
    rw [map_mul, involute_ι, neg_mul, map_neg, contractLeft_ι_mul, hx, contractLeft_ι_mul,
      map_sub, map_smul, map_mul, involute_ι]
    simp only [mul_neg, neg_mul, sub_neg_eq_add, neg_add]

lemma OMA.S2303b.cl_mul_ι (d : Module.Dual R M) (m : M) (x : CliffordAlgebra Q) :
    contractLeft d (x * ι Q m) = contractLeft d x * ι Q m + d m • involute x := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r =>
    rw [contractLeft_algebraMap_mul, contractLeft_ι, contractLeft_algebraMap, zero_mul, zero_add,
      AlgHom.commutes, Algebra.smul_def, ← map_mul, ← map_mul, mul_comm]
  | add x y hx hy => rw [add_mul, map_add, map_add, hx, hy, map_add, add_mul, smul_add]; abel
  | ι_mul x m' hx =>
    rw [mul_assoc, contractLeft_ι_mul, hx, contractLeft_ι_mul, map_mul, involute_ι, sub_mul,
      smul_mul_assoc, mul_add, mul_assoc, mul_smul_comm, neg_mul, smul_neg]
    abel

lemma OMA.S2303b.cr_ι_mul (d : Module.Dual R M) (m : M) (x : CliffordAlgebra Q) :
    contractRight (ι Q m * x) d = ι Q m * contractRight x d + d m • involute x := by
  rw [contractRight_eq, reverse.map_mul, reverse_ι, OMA.S2303b.cl_mul_ι, map_add, reverse.map_mul,
    reverse_ι, map_smul, reverse_involute, reverse_reverse, contractRight_eq]

lemma OMA.S2303b.comm (e e' : Module.Dual R M) (x : CliffordAlgebra Q) :
    contractLeft e (contractRight x e') = contractRight (contractLeft e x) e' := by
  induction x using CliffordAlgebra.left_induction with
  | algebraMap r => rw [contractRight_algebraMap, contractLeft_algebraMap, map_zero,
      map_zero, LinearMap.zero_apply]
  | add x y hx hy => rw [map_add, LinearMap.add_apply, map_add, hx, hy, map_add, map_add,
      LinearMap.add_apply]
  | ι_mul x m hx =>
    rw [OMA.S2303b.cr_ι_mul, map_add, contractLeft_ι_mul, hx, map_smul, OMA.S2303b.cl_involute,
      contractLeft_ι_mul, map_sub, LinearMap.sub_apply, map_smul, LinearMap.smul_apply,
      OMA.S2303b.cr_ι_mul]
    simp only [smul_neg]
    abel
end

theorem OMA.solution : type_of% @OMA.S_arxiv_2303_06462.main := by
  intro H _ a b
  constructor
  · intro x
    rcases a with e | c
    · exact ⟨contractLeft_contractLeft (d := e) x, contractRight_contractRight (d := e) x⟩
    · simp only [outgoing, incoming]
      refine ⟨?_, ?_⟩
      · rw [← mul_assoc, ExteriorAlgebra.ι_sq_zero, zero_mul]
      · rw [mul_assoc, ExteriorAlgebra.ι_sq_zero, mul_zero]
  · intro hab x
    rcases a with e | c <;> rcases b with e' | c' <;> simp only [Compatible] at hab <;>
      simp only [outgoing, incoming]
    · exact ⟨contractLeft_comm (d := e) (d' := e') x, contractRight_comm (d := e') (d' := e) x,
        OMA.S2303b.comm e e' x⟩
    · refine ⟨?_, ?_, ?_⟩
      · rw [contractLeft_ι_mul, hab, zero_smul, zero_sub]
      · rw [contractRight_mul_ι, hab, zero_smul, zero_sub]
      · exact OMA.S2303b.left e c' hab x
    · refine ⟨?_, ?_, ?_⟩
      · rw [contractLeft_ι_mul, hab, zero_smul, zero_sub, neg_neg]
      · rw [contractRight_mul_ι, hab, zero_smul, zero_sub, neg_neg]
      · exact (OMA.S2303b.right e' c hab x).symm
    · refine ⟨?_, ?_, ?_⟩
      · have hs : ExteriorAlgebra.ι ℤ c * ExteriorAlgebra.ι ℤ c' =
            -(ExteriorAlgebra.ι ℤ c' * ExteriorAlgebra.ι ℤ c) :=
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap c c')
        rw [← mul_assoc, ← mul_assoc, hs, neg_mul]
      · have hs : ExteriorAlgebra.ι ℤ c' * ExteriorAlgebra.ι ℤ c =
            -(ExteriorAlgebra.ι ℤ c * ExteriorAlgebra.ι ℤ c') :=
          eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap c' c)
        rw [mul_assoc, mul_assoc, hs, mul_neg]
      · rw [mul_assoc]
