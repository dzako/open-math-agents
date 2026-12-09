import OMAStatements.S_mo_496157
import Mathlib

/-!
# Counterexample to universal representation of cyclic cubic norm forms by `cubic a b`

We disprove `OMA.S_mo_496157.main` using the cyclic cubic field `K = ℚ(2 cos(2π/7))`
constructed as `AdjoinRoot (X^3 + X^2 - 2*X - 1)` (lifted to the target universe
via `ULift`). Using `π = α - 2` (`π^3 + 7 π^2 + 14 π + 7 = 0`), we show via the
`3 × 3` trace matrix and `7`-divisibility of norms and traces that `{1, π, π^2}` is
a `ℤ`-basis of `𝓞 K`. For any `a, b : ℤ` and `T ∈ GL₃(ℤ)`, `cubic a b (T x) mod 3`
is additive and hence vanishes on one of `![0,1,0], ![0,0,1], ![0,1,1], ![0,1,-1]`,
whereas their norms in `K` are `-7, 49, -7, -203`, none divisible by `3`.
-/

namespace OMA.P_mo_496157

open Polynomial
open scoped NumberField

private noncomputable def fPoly : Polynomial ℚ :=
  X ^ 3 + X ^ 2 - 2 * X - 1

private lemma fPoly_natDegree : fPoly.natDegree = 3 := by
  dsimp [fPoly]
  compute_degree!

private lemma fPoly_monic : fPoly.Monic := by
  have heq : fPoly = X ^ 3 + (X ^ 2 - 2 * X - 1) := by dsimp [fPoly]; ring
  rw [heq]
  exact (monic_X_pow 3).add_of_left (by compute_degree!)

private lemma fPoly_irred : Irreducible fPoly := by
  rw [fPoly_monic.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by simp [fPoly_natDegree]) (by simp [fPoly_natDegree])]
  rw [Multiset.eq_zero_iff_forall_notMem]
  intro r hr
  have heval : fPoly.eval r = 0 := by
    rwa [mem_roots fPoly_monic.ne_zero, IsRoot.def] at hr
  dsimp [fPoly] at heval
  simp only [eval_sub, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat, eval_one] at heval
  have hnum_den : (r.num : ℚ) / (r.den : ℚ) = r := Rat.num_div_den r
  have hden_ne : (r.den : ℚ) ≠ 0 := by exact_mod_cast r.den_nz
  have hZ : r.num ^ 3 + r.num ^ 2 * (r.den : ℤ) - 2 * r.num * (r.den : ℤ) ^ 2 -
      (r.den : ℤ) ^ 3 = 0 := by
    have hq : ((r.num ^ 3 + r.num ^ 2 * (r.den : ℤ) - 2 * r.num * (r.den : ℤ) ^ 2 -
        (r.den : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
      push_cast
      rw [← hnum_den] at heval
      field_simp [hden_ne] at heval
      linarith
    exact_mod_cast hq
  have hcop : IsCoprime r.num (r.den : ℤ) := by
    have h0 : IsCoprime (r.num.natAbs : ℤ) (r.den : ℤ) := r.reduced.isCoprime
    rcases Int.natAbs_eq r.num with hpos | hneg
    · rw [hpos]
      exact h0
    · rcases h0 with ⟨u, v, huv⟩
      refine ⟨-u, v, ?_⟩
      rw [hneg]
      linear_combination huv
  have hcop3 : IsCoprime (r.num ^ 3) (r.den : ℤ) := hcop.pow_left
  have hdvd_den : (r.den : ℤ) ∣ r.num ^ 3 := by
    refine ⟨-(r.num ^ 2 - 2 * r.num * (r.den : ℤ) - (r.den : ℤ) ^ 2), ?_⟩
    linarith
  have hdvd1 : (r.den : ℤ) ∣ 1 := by
    rcases hcop3 with ⟨u, v, huv⟩
    rcases hdvd_den with ⟨k, hk⟩
    refine ⟨u * k + v, ?_⟩
    calc
      1 = u * r.num ^ 3 + v * (r.den : ℤ) := huv.symm
      _ = u * ((r.den : ℤ) * k) + v * (r.den : ℤ) := by rw [hk]
      _ = (r.den : ℤ) * (u * k + v) := by ring
  have hden1 : r.den = 1 := by
    rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd1) with h | h
    · exact_mod_cast h
    · omega
  have hdvd_num : r.num ∣ 1 := by
    rw [hden1] at hZ
    push_cast at hZ
    refine ⟨r.num ^ 2 + r.num - 2, ?_⟩
    calc
      (1 : ℤ) = r.num ^ 3 + r.num ^ 2 * 1 - 2 * r.num * 1 := by linarith [hZ]
      _ = r.num * (r.num ^ 2 + r.num - 2) := by ring
  rcases Int.isUnit_iff.mp (isUnit_of_dvd_one hdvd_num) with h | h
  · rw [hden1, h] at hZ; norm_num at hZ
  · rw [hden1, h] at hZ; norm_num at hZ

private local instance instFactIrred : Fact (Irreducible fPoly) := ⟨fPoly_irred⟩

private abbrev K : Type := AdjoinRoot fPoly

private noncomputable def pbK : PowerBasis ℚ K :=
  AdjoinRoot.powerBasis fPoly_monic.ne_zero

private lemma pbK_dim : pbK.dim = 3 := by
  dsimp [pbK]
  rw [AdjoinRoot.powerBasis_dim, fPoly_natDegree]

private local instance instNumberFieldK : NumberField K :=
  { to_finiteDimensional := pbK.finite }

private lemma finrank_K : Module.finrank ℚ K = 3 := by
  rw [pbK.finrank, pbK_dim]

private noncomputable def α : K := AdjoinRoot.root fPoly

private lemma α_eq_gen : α = pbK.gen := rfl

private lemma α_poly : α ^ 3 + α ^ 2 - 2 * α - 1 = 0 := by
  have h : aeval α fPoly = 0 := by
    dsimp [α]
    rw [aeval_def]
    change eval₂ (AdjoinRoot.of fPoly) (AdjoinRoot.root fPoly) fPoly = 0
    exact AdjoinRoot.eval₂_root fPoly
  dsimp [fPoly] at h
  simp only [map_sub, map_add, map_pow, aeval_X, map_mul, map_one] at h
  rw [map_ofNat] at h
  exact h

private lemma fPoly_factor_in (L : Type*) [Field L] [Algebra ℚ L] (β : L)
    (hβ : β ^ 3 + β ^ 2 - 2 * β - 1 = 0) :
    fPoly.map (algebraMap ℚ L) =
      (X - C β) * (X - C (β ^ 2 - 2)) * (X - C (1 - β - β ^ 2)) := by
  let r₁ : L := β
  let r₂ : L := β ^ 2 - 2
  let r₃ : L := 1 - β - β ^ 2
  have hs1 : r₁ + r₂ + r₃ = -1 := by dsimp [r₁, r₂, r₃]; ring
  have hs2 : r₁ * r₂ + r₁ * r₃ + r₂ * r₃ = -2 := by
    dsimp [r₁, r₂, r₃]
    calc
      β * (β ^ 2 - 2) + β * (1 - β - β ^ 2) + (β ^ 2 - 2) * (1 - β - β ^ 2)
          = -2 - β * (β ^ 3 + β ^ 2 - 2 * β - 1) := by ring
      _ = -2 := by rw [hβ]; ring
  have hs3 : r₁ * r₂ * r₃ = 1 := by
    dsimp [r₁, r₂, r₃]
    calc
      β * (β ^ 2 - 2) * (1 - β - β ^ 2)
          = 1 + (1 - β ^ 2) * (β ^ 3 + β ^ 2 - 2 * β - 1) := by ring
      _ = 1 := by rw [hβ]; ring
  have hmap : fPoly.map (algebraMap ℚ L) = X ^ 3 + X ^ 2 - 2 * X - 1 := by
    dsimp [fPoly]
    simp [Polynomial.map_ofNat]
  have hrhs : (X - C r₁) * (X - C r₂) * (X - C r₃) =
      X ^ 3 - C (r₁ + r₂ + r₃) * X ^ 2 + C (r₁ * r₂ + r₁ * r₃ + r₂ * r₃) * X -
        C (r₁ * r₂ * r₃) := by
    simp only [map_add, map_mul]
    ring
  rw [hmap, hrhs, hs1, hs2, hs3]
  simp only [map_neg, map_one, map_ofNat]
  ring

private lemma fPoly_splits_in (L : Type*) [Field L] [Algebra ℚ L] (β : L)
    (hβ : β ^ 3 + β ^ 2 - 2 * β - 1 = 0) :
    (fPoly.map (algebraMap ℚ L)).Splits := by
  rw [splits_iff_exists_multiset]
  refine ⟨{β, β ^ 2 - 2, 1 - β - β ^ 2}, ?_⟩
  rw [leadingCoeff_map_of_injective (algebraMap ℚ L).injective, fPoly_monic.leadingCoeff,
    map_one, C_1, one_mul]
  simpa [mul_assoc] using fPoly_factor_in L β hβ

private noncomputable def π : K := α - 2

private lemma π_poly : π ^ 3 + 7 * π ^ 2 + 14 * π + 7 = 0 := by
  dsimp [π]
  calc
    (α - 2) ^ 3 + 7 * (α - 2) ^ 2 + 14 * (α - 2) + 7
        = α ^ 3 + α ^ 2 - 2 * α - 1 := by ring
    _ = 0 := α_poly

private lemma π_integral : IsIntegral ℤ π := by
  let g : Polynomial ℤ := X ^ 3 + (7 * X ^ 2 + 14 * X + 7)
  have hg : g.Monic := (monic_X_pow 3).add_of_left (by compute_degree!)
  refine ⟨g, hg, ?_⟩
  dsimp [g]
  simp only [eval₂_add, eval₂_pow, eval₂_X, eval₂_mul, eval₂_ofNat]
  linear_combination π_poly

private noncomputable def πInt : 𝓞 K := ⟨π, π_integral⟩

private lemma ringInt_coe_add (x y : 𝓞 K) : ((x + y : 𝓞 K) : K) = (x : K) + (y : K) := rfl
private lemma ringInt_coe_sub (x y : 𝓞 K) : ((x - y : 𝓞 K) : K) = (x : K) - (y : K) := rfl
private lemma ringInt_coe_one : ((1 : 𝓞 K) : K) = 1 := rfl
private lemma ringInt_coe_πInt : (πInt : K) = π := rfl
private lemma ringInt_coe_sq (x : 𝓞 K) : ((x ^ 2 : 𝓞 K) : K) = (x : K) ^ 2 := by
  rw [sq, sq]
  rfl
private lemma ringInt_coe_zsmul (n : ℤ) (x : 𝓞 K) : ((n • x : 𝓞 K) : K) = (n : K) * (x : K) := by
  change algebraMap (𝓞 K) K (n • x) = (n : K) * algebraMap (𝓞 K) K x
  rw [map_zsmul, zsmul_eq_mul]

private lemma bπ_li : LinearIndependent ℚ ![1, π, π ^ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i
  rw [Fin.sum_univ_three] at hc
  dsimp [π] at hc
  have hc' : (c 0 - 2 * c 1 + 4 * c 2) • (1 : K) + (c 1 - 4 * c 2) • α + c 2 • α ^ 2 = 0 := by
    simp only [Algebra.smul_def, eq_ratCast, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_ofNat] at hc ⊢
    linear_combination hc
  let bα : Module.Basis (Fin 3) ℚ K := pbK.basis.reindex (finCongr pbK_dim)
  have hpb : ∑ j : Fin 3, (![c 0 - 2 * c 1 + 4 * c 2, c 1 - 4 * c 2, c 2] j) • bα j = 0 := by
    rw [Fin.sum_univ_three]
    have hb0 : bα 0 = 1 := by simp [bα]
    have hb1 : bα 1 = α := by simp [bα, α_eq_gen]
    have hb2 : bα 2 = α ^ 2 := by simp [bα, α_eq_gen]
    rw [hb0, hb1, hb2]
    exact hc'
  have hzero := (Fintype.linearIndependent_iff.mp bα.linearIndependent) _ hpb
  have h2 : c 2 = 0 := by simpa using hzero 2
  have h1 : c 1 = 0 := by
    have h' : c 1 - 4 * c 2 = 0 := by simpa using hzero 1
    linarith
  have h0 : c 0 = 0 := by
    have h' : c 0 - 2 * c 1 + 4 * c 2 = 0 := by simpa using hzero 0
    linarith
  fin_cases i
  · simpa using h0
  · simpa using h1
  · simpa using h2

private noncomputable def bπ : Module.Basis (Fin 3) ℚ K :=
  basisOfLinearIndependentOfCardEqFinrank bπ_li (by rw [finrank_K, Fintype.card_fin])

private lemma bπ_apply0 : bπ 0 = 1 := by simp [bπ]
private lemma bπ_apply1 : bπ 1 = π := by simp [bπ]
private lemma bπ_apply2 : bπ 2 = π ^ 2 := by simp [bπ]

private noncomputable def leftMulMat (u v w : ℚ) : Matrix (Fin 3) (Fin 3) ℚ :=
  ![![u, -7 * w, -7 * v + 49 * w],
    ![v, u - 14 * w, -14 * v + 91 * w],
    ![w, v - 7 * w, u - 7 * v + 35 * w]]

private lemma leftMulMatrix_bπ (u v w : ℚ) :
    Algebra.leftMulMatrix bπ (u • (1 : K) + v • π + w • π ^ 2) = leftMulMat u v w := by
  set x : K := u • (1 : K) + v • π + w • π ^ 2
  have hx0 : x * bπ 0 = u • bπ 0 + v • bπ 1 + w • bπ 2 := by
    rw [bπ_apply0, bπ_apply1, bπ_apply2, mul_one]
  have hx1 : x * bπ 1 =
      (-7 * w) • bπ 0 + (u - 14 * w) • bπ 1 + (v - 7 * w) • bπ 2 := by
    rw [bπ_apply0, bπ_apply1, bπ_apply2]
    dsimp [x]
    simp only [Algebra.smul_def, eq_ratCast, Rat.cast_sub, Rat.cast_mul, Rat.cast_neg,
      Rat.cast_ofNat]
    linear_combination (w : K) * π_poly
  have hx2 : x * bπ 2 =
      (-7 * v + 49 * w) • bπ 0 + (-14 * v + 91 * w) • bπ 1 +
        (u - 7 * v + 35 * w) • bπ 2 := by
    rw [bπ_apply0, bπ_apply1, bπ_apply2]
    dsimp [x]
    simp only [Algebra.smul_def, eq_ratCast, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_neg, Rat.cast_ofNat]
    linear_combination ((v : K) - 7 * (w : K) + (w : K) * π) * π_poly
  have hrepr : ∀ (a b c : ℚ) (i : Fin 3),
      bπ.repr (a • bπ 0 + b • bπ 1 + c • bπ 2) i = ![a, b, c] i := by
    intro a b c i
    rw [map_add, map_add, map_smul, map_smul, map_smul]
    simp only [Finsupp.coe_add, Finsupp.coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
      Module.Basis.repr_self, Finsupp.single_apply]
    fin_cases i <;> simp
  ext i j
  rw [Algebra.leftMulMatrix_apply, LinearMap.toMatrix_apply]
  fin_cases j
  · change bπ.repr (x * bπ 0) i = leftMulMat u v w i 0
    rw [hx0, hrepr]
    fin_cases i <;> rfl
  · change bπ.repr (x * bπ 1) i = leftMulMat u v w i 1
    rw [hx1, hrepr]
    fin_cases i <;> rfl
  · change bπ.repr (x * bπ 2) i = leftMulMat u v w i 2
    rw [hx2, hrepr]
    fin_cases i <;> rfl

private lemma trace_bπ (u v w : ℚ) :
    Algebra.trace ℚ K (u • (1 : K) + v • π + w • π ^ 2) = 3 * u - 7 * v + 21 * w := by
  rw [Algebra.trace_eq_matrix_trace bπ, leftMulMatrix_bπ, Matrix.trace_fin_three]
  simp [leftMulMat]
  ring

private lemma norm_bπ_zero_u (v w : ℚ) :
    Algebra.norm ℚ ((0 : ℚ) • (1 : K) + v • π + w • π ^ 2) =
      -7 * (v ^ 3 - 7 * v ^ 2 * w + 14 * v * w ^ 2 - 7 * w ^ 3) := by
  rw [Algebra.norm_eq_matrix_det bπ, leftMulMatrix_bπ, Matrix.det_fin_three]
  simp [leftMulMat]
  ring

private lemma norm_bπ_zero_uv (w : ℚ) :
    Algebra.norm ℚ ((0 : ℚ) • (1 : K) + (0 : ℚ) • π + w • π ^ 2) = 49 * w ^ 3 := by
  rw [norm_bπ_zero_u]
  ring

private lemma isIntegral_rat_iff_exists_int {q : ℚ} : IsIntegral ℤ q ↔ ∃ k : ℤ, (k : ℚ) = q := by
  constructor
  · intro hq
    exact IsIntegrallyClosed.isIntegral_iff.mp hq
  · rintro ⟨k, rfl⟩
    refine ⟨X - C k, monic_X_sub_C k, by simp⟩

private lemma dvd_seven_of_dvd_pow_three {m : ℤ} (h : (7 : ℤ) ∣ m ^ 3) : (7 : ℤ) ∣ m := by
  have hp : Nat.Prime 7 := by decide
  have h3abs : (7 : ℤ) ∣ |m| ^ 3 := by
    rw [← abs_pow]
    rcases le_or_gt 0 (m ^ 3) with h3 | h3
    · rwa [abs_of_nonneg h3]
    · rw [abs_of_neg h3]
      exact dvd_neg.mpr h
  have hnat : 7 ∣ m.natAbs ^ 3 := by
    rw [← Int.natCast_dvd_natCast]
    push_cast
    exact h3abs
  have hd : (7 : ℤ) ∣ |m| := by
    have h' : (7 : ℤ) ∣ (m.natAbs : ℤ) := Int.natCast_dvd_natCast.mpr (hp.dvd_of_dvd_pow hnat)
    simpa using h'
  rcases le_or_gt 0 m with hm | hm
  · rwa [abs_of_nonneg hm] at hd
  · rw [abs_of_neg hm] at hd
    exact dvd_neg.mp hd

private lemma ringOfIntegers_basis_span (y : 𝓞 K) :
    ∃ a b c : ℤ, y = a • (1 : 𝓞 K) + b • πInt + c • πInt ^ 2 := by
  let c₀ : ℚ := bπ.repr (y : K) 0
  let c₁ : ℚ := bπ.repr (y : K) 1
  let c₂ : ℚ := bπ.repr (y : K) 2
  have hy_eq : (y : K) = c₀ • (1 : K) + c₁ • π + c₂ • π ^ 2 := by
    have hs := bπ.sum_repr (y : K)
    rw [Fin.sum_univ_three, bπ_apply0, bπ_apply1, bπ_apply2] at hs
    exact hs.symm
  have hy_mul1 : (y : K) * π =
      (-7 * c₂) • (1 : K) + (c₀ - 14 * c₂) • π + (c₁ - 7 * c₂) • π ^ 2 := by
    rw [hy_eq]
    simp only [Algebra.smul_def, eq_ratCast, Rat.cast_sub, Rat.cast_mul, Rat.cast_neg,
      Rat.cast_ofNat]
    linear_combination (c₂ : K) * π_poly
  have hy_mul2 : (y : K) * π ^ 2 =
      (-7 * c₁ + 49 * c₂) • (1 : K) + (-14 * c₁ + 91 * c₂) • π +
        (c₀ - 7 * c₁ + 35 * c₂) • π ^ 2 := by
    rw [hy_eq]
    simp only [Algebra.smul_def, eq_ratCast, Rat.cast_add, Rat.cast_sub, Rat.cast_mul,
      Rat.cast_neg, Rat.cast_ofNat]
    linear_combination ((c₁ : K) - 7 * (c₂ : K) + (c₂ : K) * π) * π_poly
  have ht₀_eq : Algebra.trace ℚ K (y : K) = 3 * c₀ - 7 * c₁ + 21 * c₂ := by
    rw [hy_eq, trace_bπ]
  have ht₁_eq : Algebra.trace ℚ K ((y : K) * π) = -7 * c₀ + 21 * c₁ - 70 * c₂ := by
    rw [hy_mul1, trace_bπ]; ring
  have ht₂_eq : Algebra.trace ℚ K ((y : K) * π ^ 2) = 21 * c₀ - 70 * c₁ + 245 * c₂ := by
    rw [hy_mul2, trace_bπ]; ring
  have hint0 : IsIntegral ℤ (Algebra.trace ℚ K (y : K)) :=
    Algebra.isIntegral_trace y.2
  have hint1 : IsIntegral ℤ (Algebra.trace ℚ K ((y : K) * π)) :=
    Algebra.isIntegral_trace (y.2.mul π_integral)
  have hint2 : IsIntegral ℤ (Algebra.trace ℚ K ((y : K) * π ^ 2)) :=
    Algebra.isIntegral_trace (y.2.mul (π_integral.pow 2))
  obtain ⟨k₀, hk₀⟩ := isIntegral_rat_iff_exists_int.mp hint0
  obtain ⟨k₁, hk₁⟩ := isIntegral_rat_iff_exists_int.mp hint1
  obtain ⟨k₂, hk₂⟩ := isIntegral_rat_iff_exists_int.mp hint2
  let a₀ : ℤ := 35 * k₀ + 35 * k₁ + 7 * k₂
  let b₀ : ℤ := 35 * k₀ + 42 * k₁ + 9 * k₂
  let d₀ : ℤ := 7 * k₀ + 9 * k₁ + 2 * k₂
  have hc₀ : c₀ = (a₀ : ℚ) / 7 := by
    dsimp [a₀]
    push_cast
    rw [hk₀, hk₁, hk₂, ht₀_eq, ht₁_eq, ht₂_eq]
    ring
  have hc₁ : c₁ = (b₀ : ℚ) / 7 := by
    dsimp [b₀]
    push_cast
    rw [hk₀, hk₁, hk₂, ht₀_eq, ht₁_eq, ht₂_eq]
    ring
  have hc₂ : c₂ = (d₀ : ℚ) / 7 := by
    dsimp [d₀]
    push_cast
    rw [hk₀, hk₁, hk₂, ht₀_eq, ht₁_eq, ht₂_eq]
    ring
  have hdvd_a : (7 : ℤ) ∣ a₀ := by
    have hq : ((3 * a₀ : ℤ) : ℚ) = ((7 * (k₀ + b₀ - 3 * d₀) : ℤ) : ℚ) := by
      push_cast
      rw [hk₀, ht₀_eq, hc₀, hc₁, hc₂]
      ring
    have hZ : 3 * a₀ = 7 * (k₀ + b₀ - 3 * d₀) := by exact_mod_cast hq
    have hdvd3a : (7 : ℤ) ∣ 3 * a₀ := ⟨k₀ + b₀ - 3 * d₀, hZ⟩
    have hcop : IsCoprime (7 : ℤ) 3 := ⟨1, -2, by norm_num⟩
    exact hcop.dvd_of_dvd_mul_left hdvd3a
  obtain ⟨a, ha₀⟩ := hdvd_a
  let y₁ : 𝓞 K := y - a • (1 : 𝓞 K)
  have hy₁_eq : (y₁ : K) = (0 : ℚ) • (1 : K) + ((b₀ : ℚ) / 7) • π + ((d₀ : ℚ) / 7) • π ^ 2 := by
    have ha' : ((a₀ : ℚ) / 7) = (a : ℚ) := by
      rw [ha₀]
      push_cast
      ring
    dsimp [y₁]
    rw [ringInt_coe_sub, ringInt_coe_zsmul, ringInt_coe_one, mul_one, hy_eq, hc₀, hc₁,
      hc₂, ha']
    simp only [Algebra.smul_def, eq_ratCast, Rat.cast_intCast]
    ring
  have hy₁_int : IsIntegral ℤ (y₁ : K) := y₁.2
  obtain ⟨n₁, hn₁⟩ := isIntegral_rat_iff_exists_int.mp (Algebra.isIntegral_norm ℚ hy₁_int)
  have hdvd_b : (7 : ℤ) ∣ b₀ := by
    have hnorm := norm_bπ_zero_u ((b₀ : ℚ) / 7) ((d₀ : ℚ) / 7)
    rw [← hy₁_eq, ← hn₁] at hnorm
    have hq : ((b₀ ^ 3 - 7 * b₀ ^ 2 * d₀ + 14 * b₀ * d₀ ^ 2 - 7 * d₀ ^ 3 : ℤ) : ℚ) =
        ((-49 * n₁ : ℤ) : ℚ) := by
      push_cast
      linarith
    have hZ : b₀ ^ 3 - 7 * b₀ ^ 2 * d₀ + 14 * b₀ * d₀ ^ 2 - 7 * d₀ ^ 3 = -49 * n₁ := by
      exact_mod_cast hq
    have hb3 : (7 : ℤ) ∣ b₀ ^ 3 :=
      ⟨-7 * n₁ + b₀ ^ 2 * d₀ - 2 * b₀ * d₀ ^ 2 + d₀ ^ 3, by linarith⟩
    exact dvd_seven_of_dvd_pow_three hb3
  obtain ⟨b, hb₀⟩ := hdvd_b
  let y₂ : 𝓞 K := y₁ - b • πInt
  have hy₂_eq : (y₂ : K) = (0 : ℚ) • (1 : K) + (0 : ℚ) • π + ((d₀ : ℚ) / 7) • π ^ 2 := by
    have hb' : ((b₀ : ℚ) / 7) = (b : ℚ) := by
      rw [hb₀]
      push_cast
      ring
    dsimp [y₂]
    rw [ringInt_coe_sub, ringInt_coe_zsmul, ringInt_coe_πInt, hy₁_eq, hb']
    simp only [Algebra.smul_def, eq_ratCast, Rat.cast_intCast]
    ring
  have hy₂_int : IsIntegral ℤ (y₂ : K) := y₂.2
  obtain ⟨n₂, hn₂⟩ := isIntegral_rat_iff_exists_int.mp (Algebra.isIntegral_norm ℚ hy₂_int)
  have hdvd_d : (7 : ℤ) ∣ d₀ := by
    have hnorm := norm_bπ_zero_uv ((d₀ : ℚ) / 7)
    rw [← hy₂_eq, ← hn₂] at hnorm
    have hq : ((d₀ ^ 3 : ℤ) : ℚ) = ((7 * n₂ : ℤ) : ℚ) := by
      push_cast
      linarith
    have hZ : d₀ ^ 3 = 7 * n₂ := by exact_mod_cast hq
    exact dvd_seven_of_dvd_pow_three ⟨n₂, hZ⟩
  obtain ⟨d, hd₀⟩ := hdvd_d
  refine ⟨a, b, d, ?_⟩
  apply Subtype.ext
  have hd' : ((d₀ : ℚ) / 7) = (d : ℚ) := by
    rw [hd₀]
    push_cast
    ring
  have hy₂_val : (y₂ : K) = (d : ℚ) * π ^ 2 := by
    rw [hy₂_eq, hd']
    simp [Algebra.smul_def, eq_ratCast]
  dsimp [y₂, y₁] at hy₂_val
  rw [ringInt_coe_sub, ringInt_coe_sub, ringInt_coe_zsmul, ringInt_coe_zsmul,
    ringInt_coe_one, ringInt_coe_πInt, Rat.cast_intCast] at hy₂_val
  change (y : K) = ((a • (1 : 𝓞 K) + b • πInt + d • πInt ^ 2 : 𝓞 K) : K)
  rw [ringInt_coe_add, ringInt_coe_add, ringInt_coe_zsmul, ringInt_coe_zsmul,
    ringInt_coe_zsmul, ringInt_coe_one, ringInt_coe_sq, ringInt_coe_πInt]
  linear_combination hy₂_val

private lemma basisInt_li : LinearIndependent ℤ ![(1 : 𝓞 K), πInt, πInt ^ 2] := by
  rw [Fintype.linearIndependent_iff]
  intro r hr i
  have hK : ∑ j : Fin 3, (r j : ℚ) • bπ j = 0 := by
    have hval : ((r 0 • (1 : 𝓞 K) + r 1 • πInt + r 2 • πInt ^ 2 : 𝓞 K) : K) = 0 := by
      have hsum : r 0 • (1 : 𝓞 K) + r 1 • πInt + r 2 • πInt ^ 2 = 0 := by
        simpa [Fin.sum_univ_three] using hr
      rw [hsum]
      rfl
    rw [ringInt_coe_add, ringInt_coe_add, ringInt_coe_zsmul, ringInt_coe_zsmul,
      ringInt_coe_zsmul, ringInt_coe_one, ringInt_coe_sq, ringInt_coe_πInt, mul_one] at hval
    rw [Fin.sum_univ_three, bπ_apply0, bπ_apply1, bπ_apply2]
    simp only [Algebra.smul_def, eq_ratCast, Rat.cast_intCast, mul_one]
    exact hval
  have hzero := (Fintype.linearIndependent_iff.mp bπ.linearIndependent) _ hK i
  exact_mod_cast hzero

private noncomputable def basisInt : Module.Basis (Fin 3) ℤ (𝓞 K) :=
  Module.Basis.mk basisInt_li (by
    intro y _
    obtain ⟨a, b, c, rfl⟩ := ringOfIntegers_basis_span y
    refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
    · exact Submodule.smul_mem _ a (Submodule.subset_span ⟨0, rfl⟩)
    · exact Submodule.smul_mem _ b (Submodule.subset_span ⟨1, rfl⟩)
    · exact Submodule.smul_mem _ c (Submodule.subset_span ⟨2, rfl⟩))

private lemma basisInt_0 : basisInt 0 = 1 := by simp [basisInt]
private lemma basisInt_1 : basisInt 1 = πInt := by simp [basisInt]
private lemma basisInt_2 : basisInt 2 = πInt ^ 2 := by simp [basisInt]

private lemma basisInt_equivFun_symm (v : Fin 3 → ℤ) :
    (basisInt.equivFun.symm v : K) =
      (v 0 : ℚ) • (1 : K) + (v 1 : ℚ) • π + (v 2 : ℚ) • π ^ 2 := by
  rw [Module.Basis.equivFun_symm_apply, Fin.sum_univ_three, basisInt_0, basisInt_1, basisInt_2]
  rw [ringInt_coe_add, ringInt_coe_add, ringInt_coe_zsmul, ringInt_coe_zsmul,
    ringInt_coe_zsmul, ringInt_coe_one, ringInt_coe_sq, ringInt_coe_πInt, mul_one]
  simp only [Algebra.smul_def, eq_ratCast, Rat.cast_intCast, mul_one]

private lemma normForm_basisInt_zero (b c : ℤ) :
    OMA.S_mo_496157.normForm basisInt ![0, b, c] =
      -7 * ((b : ℚ) ^ 3 - 7 * (b : ℚ) ^ 2 * (c : ℚ) + 14 * (b : ℚ) * (c : ℚ) ^ 2 -
        7 * (c : ℚ) ^ 3) := by
  dsimp [OMA.S_mo_496157.normForm]
  rw [basisInt_equivFun_symm]
  rw [show (![0, b, c] 0 : ℤ) = 0 by rfl, show (![0, b, c] 1 : ℤ) = b by rfl,
    show (![0, b, c] 2 : ℤ) = c by rfl, Int.cast_zero]
  exact norm_bπ_zero_u (b : ℚ) (c : ℚ)

private lemma cubic_mod_three (a b : ℤ) (x : Fin 3 → ℤ) :
    (OMA.S_mo_496157.cubic a b x : ZMod 3) =
      -(x 0 : ZMod 3) +
        (((a ^ 2 - a * b + b ^ 2) * (2 * a - b) : ℤ) : ZMod 3) *
          ((x 1 : ZMod 3) + (x 2 : ZMod 3)) := by
  dsimp [OMA.S_mo_496157.cubic]
  push_cast
  have h3 : (3 : ZMod 3) = 0 := by decide
  have hpow3 : ∀ z : ZMod 3, z ^ 3 = z := by decide
  rw [h3, hpow3 (x 0 : ZMod 3), hpow3 (x 1 : ZMod 3), hpow3 (x 2 : ZMod 3)]
  ring

private lemma disproof_aux : ¬ (type_of% @OMA.S_mo_496157.main) := by
  intro hmain
  let Ku := ULift K
  let : CharZero Ku := ⟨fun m n h => by
    have h' : (m : K) = (n : K) := congrArg ULift.down h
    exact Nat.cast_injective h'⟩
  let eRing : Ku ≃+* K :=
    { toFun := ULift.down
      invFun := ULift.up
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl }
  let eAlg : Ku ≃ₐ[ℚ] K :=
    { eRing with
      commutes' := fun q => by
        simp only [eq_ratCast]
        exact map_ratCast eRing q }
  let : NumberField Ku :=
    { to_finiteDimensional := eAlg.symm.toLinearEquiv.finiteDimensional }
  have hsplitKu : IsSplittingField ℚ Ku fPoly := by
    refine ⟨?_, ?_⟩
    · exact fPoly_splits_in Ku (eAlg.symm α) (by
        rw [← map_pow, ← map_pow, ← map_ofNat eAlg.symm, ← map_mul, ← map_add, ← map_sub,
          ← map_one eAlg.symm, ← map_sub, α_poly, map_zero])
    · have hα_mem : eAlg.symm α ∈ fPoly.rootSet Ku := by
        rw [mem_rootSet]
        refine ⟨fPoly_monic.ne_zero, ?_⟩
        have h : aeval α fPoly = 0 := by
          dsimp [α]
          rw [aeval_def]
          change eval₂ (AdjoinRoot.of fPoly) (AdjoinRoot.root fPoly) fPoly = 0
          exact AdjoinRoot.eval₂_root fPoly
        change aeval (eAlg.symm.toAlgHom α) fPoly = 0
        rw [Polynomial.aeval_algHom_apply, h, map_zero]
      have htop : Algebra.adjoin ℚ {eAlg.symm α} = ⊤ := by
        have h1 : Algebra.adjoin ℚ {α} = ⊤ := by
          rw [α_eq_gen]
          exact pbK.adjoin_gen_eq_top
        rw [eq_top_iff]
        intro x _
        have hx : eAlg x ∈ Algebra.adjoin ℚ ({α} : Set K) := h1 ▸ trivial
        have him : (Algebra.adjoin ℚ ({α} : Set K)).map eAlg.symm.toAlgHom ≤
            Algebra.adjoin ℚ ({eAlg.symm α} : Set Ku) := by
          rw [AlgHom.map_adjoin, Set.image_singleton]
          rfl
        have hmem := him ⟨eAlg x, hx, rfl⟩
        simpa [eAlg, eRing] using hmem
      rw [eq_top_iff, ← htop]
      exact Algebra.adjoin_mono (Set.singleton_subset_iff.mpr hα_mem)
  let : Normal ℚ Ku :=
    have : IsSplittingField ℚ Ku fPoly := hsplitKu
    Normal.of_isSplittingField fPoly
  let : IsGalois ℚ Ku := ⟨⟩
  have hdimKu : Module.finrank ℚ Ku = 3 := by
    rw [eAlg.toLinearEquiv.finrank_eq, finrank_K]
  let eO : 𝓞 K ≃ₗ[ℤ] 𝓞 Ku :=
    { toFun := fun x => ⟨eAlg.symm x.1, x.2.map eAlg.symm.toAlgHom⟩
      invFun := fun x => ⟨eAlg x.1, x.2.map eAlg.toAlgHom⟩
      left_inv := fun x => Subtype.ext rfl
      right_inv := fun x => Subtype.ext rfl
      map_add' := fun x y => Subtype.ext rfl
      map_smul' := fun r x => Subtype.ext (by
        change eAlg.symm ((r : ℤ) • x.1) = (r : ℤ) • eAlg.symm x.1
        rw [map_zsmul]) }
  let basisKu : Module.Basis (Fin 3) ℤ (𝓞 Ku) := basisInt.map eO
  have h0Ku : basisKu 0 = 1 := by
    apply Subtype.ext
    change eAlg.symm ((basisInt 0 : 𝓞 K) : K) = 1
    rw [basisInt_0]
    exact map_one eAlg.symm
  obtain ⟨a, b, T, hT⟩ := hmain Ku hdimKu basisKu h0Ku
  have hnorm_eq : ∀ v : Fin 3 → ℤ,
      OMA.S_mo_496157.normForm basisKu v = OMA.S_mo_496157.normForm basisInt v := by
    intro v
    dsimp [OMA.S_mo_496157.normForm]
    have hvec : (basisKu.equivFun.symm v : Ku) = eAlg.symm (basisInt.equivFun.symm v : K) := by
      have hO : basisKu.equivFun.symm v = eO (basisInt.equivFun.symm v) := by
        rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply,
          Fin.sum_univ_three, Fin.sum_univ_three]
        simp only [basisKu, Module.Basis.map_apply, map_add, map_smul]
      exact congrArg (fun z : 𝓞 Ku => (z : Ku)) hO
    rw [hvec, Algebra.norm_eq_of_algEquiv eAlg.symm]
  let ψ : (Fin 3 → ℤ) →+ ZMod 3 :=
    { toFun := fun x => (OMA.S_mo_496157.cubic a b (T x) : ZMod 3)
      map_zero' := by
        rw [map_zero, cubic_mod_three]
        simp
      map_add' := fun x y => by
        rw [map_add, cubic_mod_three, cubic_mod_three, cubic_mod_three]
        simp only [Pi.add_apply, Int.cast_add]
        ring }
  let v₁ : Fin 3 → ℤ := ![0, 1, 0]
  let v₂ : Fin 3 → ℤ := ![0, 0, 1]
  let v₃ : Fin 3 → ℤ := ![0, 1, 1]
  let v₄ : Fin 3 → ℤ := ![0, 1, -1]
  have hv3 : v₃ = v₁ + v₂ := by ext i; fin_cases i <;> rfl
  have hv4 : v₄ + v₂ = v₁ := by ext i; fin_cases i <;> rfl
  have hψ3 : ψ v₃ = ψ v₁ + ψ v₂ := by rw [hv3, map_add]
  have hψ4 : ψ v₄ = ψ v₁ - ψ v₂ := by
    have h := congrArg ψ hv4
    rw [map_add] at h
    exact eq_sub_of_add_eq h
  have hzero_case : ψ v₁ = 0 ∨ ψ v₂ = 0 ∨ ψ v₃ = 0 ∨ ψ v₄ = 0 := by
    rw [hψ3, hψ4]
    have hcomb : ∀ y₁ y₂ : ZMod 3, y₁ = 0 ∨ y₂ = 0 ∨ y₁ + y₂ = 0 ∨ y₁ - y₂ = 0 := by decide
    exact hcomb (ψ v₁) (ψ v₂)
  have hnorm_v1 : OMA.S_mo_496157.normForm basisInt v₁ = -7 := by
    dsimp [v₁]
    rw [normForm_basisInt_zero]
    norm_num
  have hnorm_v2 : OMA.S_mo_496157.normForm basisInt v₂ = 49 := by
    dsimp [v₂]
    rw [normForm_basisInt_zero]
    norm_num
  have hnorm_v3 : OMA.S_mo_496157.normForm basisInt v₃ = -7 := by
    dsimp [v₃]
    rw [normForm_basisInt_zero]
    norm_num
  have hnorm_v4 : OMA.S_mo_496157.normForm basisInt v₄ = -203 := by
    dsimp [v₄]
    rw [normForm_basisInt_zero]
    norm_num
  have hdvd_contr : ∀ v : Fin 3 → ℤ, ψ v = 0 →
      (OMA.S_mo_496157.normForm basisInt v = -7 ∨
        OMA.S_mo_496157.normForm basisInt v = 49 ∨
        OMA.S_mo_496157.normForm basisInt v = -203) → False := by
    intro v hv hval
    have h3 : (3 : ℤ) ∣ OMA.S_mo_496157.cubic a b (T v) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ 3).mp hv
    have heq := (hnorm_eq v).symm.trans (hT v)
    rcases h3 with ⟨m, hm⟩
    rw [hm] at heq
    rcases hval with hv' | hv' | hv' <;> rw [hv'] at heq
    · have : (-7 : ℤ) = 3 * m := by exact_mod_cast heq
      omega
    · have : (49 : ℤ) = 3 * m := by exact_mod_cast heq
      omega
    · have : (-203 : ℤ) = 3 * m := by exact_mod_cast heq
      omega
  rcases hzero_case with h1 | h2 | h3 | h4
  · exact hdvd_contr v₁ h1 (Or.inl hnorm_v1)
  · exact hdvd_contr v₂ h2 (Or.inr (Or.inl hnorm_v2))
  · exact hdvd_contr v₃ h3 (Or.inl hnorm_v3)
  · exact hdvd_contr v₄ h4 (Or.inr (Or.inr hnorm_v4))

end OMA.P_mo_496157

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_496157.main) := OMA.P_mo_496157.disproof_aux
