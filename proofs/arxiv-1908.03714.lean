import OMAStatements.S_arxiv_1908_03714
import Mathlib

namespace OMA.P_arxiv_1908_03714

open Matrix OMA.S_arxiv_1908_03714

section Generic

variable {V : Type*} [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]

omit [FiniteDimensional ℚ V] in
lemma pow_comm_apply (f : Module.End ℚ V) (m : ℕ) (x : V) :
    f ((f ^ m) x) = (f ^ m) (f x) := by
  rw [← Module.End.mul_apply, ← Module.End.mul_apply, ← pow_succ', pow_succ]

lemma iSup_ker_eq (f : Module.End ℚ V) :
    (⨆ m : ℕ, LinearMap.ker (f ^ m)) = LinearMap.ker (f ^ Module.finrank ℚ V) :=
  le_antisymm (iSup_le fun m => Module.End.ker_pow_le_ker_pow_finrank f m)
    (le_iSup (fun m : ℕ => LinearMap.ker (f ^ m)) _)

lemma range_inv (f : Module.End ℚ V) (x : V)
    (hx : x ∈ ⨅ m : ℕ, LinearMap.range (f ^ m)) :
    f x ∈ ⨅ m : ℕ, LinearMap.range (f ^ m) := by
  rw [Submodule.mem_iInf] at hx ⊢
  intro m
  obtain ⟨y, hy⟩ := hx m
  exact ⟨f y, by rw [← pow_comm_apply, hy]⟩

lemma ker_inv (f : Module.End ℚ V) (x : V)
    (hx : x ∈ ⨆ m : ℕ, LinearMap.ker (f ^ m)) :
    f x ∈ ⨆ m : ℕ, LinearMap.ker (f ^ m) := by
  rw [iSup_ker_eq, LinearMap.mem_ker] at hx ⊢
  rw [← pow_comm_apply, hx, map_zero]

omit [FiniteDimensional ℚ V] in
lemma proj_comm (p q : Submodule ℚ V) (h : IsCompl p q) (g : Module.End ℚ V)
    (hp : ∀ x ∈ p, g x ∈ p) (hq : ∀ x ∈ q, g x ∈ q) (x : V) :
    p.projection q h (g x) = g (p.projection q h x) := by
  have ha : p.projection q h x ∈ p := Submodule.projection_apply_mem h x
  have hb : x - p.projection q h x ∈ q := by
    rw [← Submodule.projection_apply_eq_zero_iff h, map_sub,
      Submodule.projection_apply_of_mem_left h ha, sub_self]
  have hx : x = p.projection q h x + (x - p.projection q h x) := by abel
  conv_lhs => rw [hx]
  rw [map_add, map_add, Submodule.projection_apply_of_mem_left h (hp _ ha),
    Submodule.projection_apply_of_mem_right h (hq _ hb), add_zero]

lemma proj_comm_pow (f : Module.End ℚ V) (h : IsCompl (⨅ m : ℕ, LinearMap.range (f ^ m))
    (⨆ m : ℕ, LinearMap.ker (f ^ m))) (m : ℕ) (x : V) :
    (⨅ m : ℕ, LinearMap.range (f ^ m)).projection _ h ((f ^ m) x) =
      (f ^ m) ((⨅ m : ℕ, LinearMap.range (f ^ m)).projection _ h x) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply,
      proj_comm _ _ h f (range_inv f) (ker_inv f), ih]

lemma pow_eq_proj (f : Module.End ℚ V) (h : IsCompl (⨅ m : ℕ, LinearMap.range (f ^ m))
    (⨆ m : ℕ, LinearMap.ker (f ^ m))) (m : ℕ) (hm : Module.finrank ℚ V ≤ m) (x : V) :
    (f ^ m) x = (f ^ m) ((⨅ m : ℕ, LinearMap.range (f ^ m)).projection _ h x) := by
  have hb : x - (⨅ m : ℕ, LinearMap.range (f ^ m)).projection _ h x ∈
      ⨆ m : ℕ, LinearMap.ker (f ^ m) := by
    rw [← Submodule.projection_apply_eq_zero_iff h, map_sub,
      Submodule.projection_apply_of_mem_left h (Submodule.projection_apply_mem h x), sub_self]
  have hk : (⨆ m : ℕ, LinearMap.ker (f ^ m)) ≤ LinearMap.ker (f ^ m) := by
    rw [iSup_ker_eq, Module.End.ker_pow_eq_ker_pow_finrank_of_le hm]
  have h2 := hk hb
  rw [LinearMap.mem_ker, map_sub, sub_eq_zero] at h2
  exact h2

end Generic

lemma vecMulLinear_pow_apply {n : ℕ} (B : Matrix (Fin n) (Fin n) ℚ) (m : ℕ) (v : Row n) :
    (B.vecMulLinear ^ m) v = v ᵥ* B ^ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [pow_succ', Module.End.mul_apply, ih]
    show (v ᵥ* B ^ m) ᵥ* B = _
    rw [vecMul_vecMul, ← pow_succ]

lemma cast_vecMul_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (z : Fin n → ℤ) (m : ℕ) :
    (fun i => (z i : ℚ)) ᵥ* rationalMatrix A ^ m = fun i => ((z ᵥ* A ^ m) i : ℚ) := by
  funext i
  have h1 : rationalMatrix A ^ m = (A ^ m).map (Int.castRingHom ℚ) := by
    rw [rationalMatrix, ← map_pow]
    rfl
  rw [h1]
  have := RingHom.map_vecMul (Int.castRingHom ℚ) (A ^ m) z i
  simpa [Function.comp_def] using this.symm

lemma nonneg_vecMul_pow {n : ℕ} (A : Matrix (Fin n) (Fin n) ℤ) (hA : ∀ i j, 0 ≤ A i j)
    (m : ℕ) : ∀ z : Fin n → ℤ, (∀ i, 0 ≤ z i) → ∀ i, 0 ≤ (z ᵥ* A ^ m) i := by
  induction m with
  | zero => intro z hz i; simpa using hz i
  | succ m ih =>
    intro z hz i
    rw [pow_succ', ← vecMul_vecMul]
    apply ih
    intro j
    simp only [vecMul, dotProduct]
    exact Finset.sum_nonneg fun k _ => mul_nonneg (hz k) (hA k j)

theorem solution_main : type_of% @OMA.S_arxiv_1908_03714.main := by
  intro n A hA B π
  have hfr : Module.finrank ℚ (Row n) = n := Module.finrank_fin_fun ℚ
  have key1 : ∀ (v : Row n) (m : ℕ), π (v ᵥ* B ^ m) = π v ᵥ* B ^ m := by
    intro v m
    have := proj_comm_pow (rationalMatrix A).vecMulLinear
      (rationalMatrix A).vecMulLinear.isCompl_iSup_ker_pow_iInf_range_pow.symm m v
    simp only [vecMulLinear_pow_apply] at this
    exact this
  have key2 : ∀ (v : Row n) (m : ℕ), n ≤ m → v ᵥ* B ^ m = π v ᵥ* B ^ m := by
    intro v m hm
    have := pow_eq_proj (rationalMatrix A).vecMulLinear
      (rationalMatrix A).vecMulLinear.isCompl_iSup_ker_pow_iInf_range_pow.symm m
      (by rw [hfr]; exact hm) v
    simp only [vecMulLinear_pow_apply] at this
    exact this
  have hmem : ∀ v : Row n, π v ∈ eventualRange A := fun v =>
    Submodule.projection_apply_mem _ v
  refine ⟨fun v m => ⟨key1 v m, key2 v m⟩, fun z => ⟨?_, ?_⟩⟩
  · refine ⟨hmem _, n, z ᵥ* A ^ n, ?_⟩
    rw [← key2 _ n le_rfl]
    exact cast_vecMul_pow A z n
  · intro hz
    refine ⟨hmem _, n, z ᵥ* A ^ n, nonneg_vecMul_pow A hA n z hz, ?_⟩
    rw [← key2 _ n le_rfl]
    exact cast_vecMul_pow A z n

end OMA.P_arxiv_1908_03714

theorem OMA.solution : type_of% @OMA.S_arxiv_1908_03714.main :=
  OMA.P_arxiv_1908_03714.solution_main
