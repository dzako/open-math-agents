import OMAStatements.S_mo_368211
import Mathlib

/-!
# Proof of MathOverflow 368211 (Question 1)

Source: https://mathoverflow.net/questions/368211
Credit: @Andyi955

We prove that for every finite-dimensional simple Lie algebra over `ℂ` (types `A_n`, `B_n`,
`C_n`, `D_n`, `E₆`, `E₇`, `E₈`, `F₄`, `G₂`), the characteristic polynomial of its Cartan
matrix splits completely over a cyclotomic field `ℚ(ζ_N)`. Since `Gal(ℚ(ζ_N)/ℚ)` is abelian
and restricts surjectively onto the Galois group of every factor of a polynomial splitting in
`ℚ(ζ_N)`, every irreducible factor over `ℤ` has abelian Galois group over `ℚ`.
-/

namespace OMA_mo_368211_Proof

open Polynomial Matrix
open scoped Polynomial

/-! ### Part 1: Cyclotomic splitting implies abelian Galois group -/

private lemma abelian_gal_of_isCyclotomic (N : ℕ) [NeZero N]
    (K : Type) [Field K] [Algebra ℚ K] [IsCyclotomicExtension {N} ℚ K]
    {f g : ℤ[X]} (hf_monic : f.Monic) (hgf : g ∣ f)
    (hsplit : (f.map (Int.castRingHom K)).Splits) :
    ∀ σ τ : (g.map (Int.castRingHom ℚ)).Gal, σ * τ = τ * σ := by
  have hmap_eq : Int.castRingHom K = (algebraMap ℚ K).comp (Int.castRingHom ℚ) := by
    ext
    simp
  have hfK : ((f.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits := by
    rwa [Polynomial.map_map, ← hmap_eq]
  have hfQ_ne : f.map (Int.castRingHom ℚ) ≠ 0 :=
    (hf_monic.map (Int.castRingHom ℚ)).ne_zero
  have hgK : ((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits :=
    hfK.of_dvd (Polynomial.map_ne_zero hfQ_ne)
      (Polynomial.map_dvd (algebraMap ℚ K) (Polynomial.map_dvd (Int.castRingHom ℚ) hgf))
  have : Fact (((g.map (Int.castRingHom ℚ)).map (algebraMap ℚ K)).Splits) := ⟨hgK⟩
  have : IsGalois ℚ K := IsCyclotomicExtension.isGalois {N} ℚ K
  have hsurj := Polynomial.Gal.restrict_surjective (g.map (Int.castRingHom ℚ)) K
  intro σ τ
  obtain ⟨σ', rfl⟩ := hsurj σ
  obtain ⟨τ', rfl⟩ := hsurj τ
  rw [← map_mul, ← map_mul]
  congr 1
  have hζ := IsCyclotomicExtension.zeta_spec N ℚ K
  apply hζ.autToPow_injective ℚ
  rw [map_mul, map_mul, mul_comm]

private lemma abelian_gal_of_splits_prim_root (N : ℕ) [NeZero N]
    {f g : ℤ[X]} (hf_monic : f.Monic) (hgf : g ∣ f)
    (hsplit : ∀ (K : Type) [Field K] {ζ : K}, IsPrimitiveRoot ζ N →
      (f.map (Int.castRingHom K)).Splits) :
    ∀ σ τ : (g.map (Int.castRingHom ℚ)).Gal, σ * τ = τ * σ := by
  have hneQ : NeZero (N : ℚ) := ⟨Nat.cast_ne_zero.mpr (NeZero.ne N)⟩
  have hcyc : @IsCyclotomicExtension {N} ℚ (CyclotomicField N ℚ) _ _
      (CyclotomicField.algebra N ℚ) :=
    @CyclotomicField.isCyclotomicExtension N _ ℚ _ hneQ
  have hζ := @IsCyclotomicExtension.zeta_spec N _ ℚ (CyclotomicField N ℚ) _ _
    (CyclotomicField.algebra N ℚ) hcyc
  exact @abelian_gal_of_isCyclotomic N _ (CyclotomicField N ℚ) _
    (CyclotomicField.algebra N ℚ) hcyc f g hf_monic hgf
    (hsplit (CyclotomicField N ℚ) hζ)

/-! ### Part 2: Root-counting splitting criterion and distinctness of `ζ^a + ζ^(-a)` -/

private lemma splits_of_roots_fin {K : Type*} [Field K] {p : K[X]} {d : ℕ}
    (hp : p ≠ 0) (hdeg : p.natDegree = d)
    (r : Fin d → K) (hinj : Function.Injective r) (hroot : ∀ i, p.IsRoot (r i)) :
    p.Splits := by
  classical
  rw [Polynomial.splits_iff_card_roots]
  have hle : (Finset.univ.image r).val ≤ p.roots := by
    rw [Multiset.le_iff_subset (Finset.univ.image r).nodup]
    intro x hx
    rw [Finset.mem_val, Finset.mem_image] at hx
    obtain ⟨i, -, rfl⟩ := hx
    exact (Polynomial.mem_roots hp).mpr (hroot i)
  have hcard1 : d ≤ p.roots.card := by
    calc d = (Finset.univ : Finset (Fin d)).card := by simp
      _ = (Finset.univ.image r).card := (Finset.card_image_of_injective _ hinj).symm
      _ = (Finset.univ.image r).val.card := rfl
      _ ≤ p.roots.card := Multiset.card_le_card hle
  have hcard2 : p.roots.card ≤ d := hdeg ▸ Polynomial.card_roots' p
  omega

private lemma add_inv_ne_of_lt {K : Type*} [Field K] {N : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) {a b : ℕ} (ha : 0 < a) (hab : a < b) (hsum : a + b < N) :
    ζ ^ a + (ζ ^ a)⁻¹ ≠ ζ ^ b + (ζ ^ b)⁻¹ := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  have ha0 : ζ ^ a ≠ 0 := pow_ne_zero a hζ0
  have hb0 : ζ ^ b ≠ 0 := pow_ne_zero b hζ0
  intro heq
  have hmul : (ζ ^ b - ζ ^ a) * (ζ ^ (a + b) - 1) = 0 := by
    have h1 : (ζ ^ a + (ζ ^ a)⁻¹) * (ζ ^ a * ζ ^ b) = (ζ ^ b + (ζ ^ b)⁻¹) * (ζ ^ a * ζ ^ b) :=
      congrArg (· * (ζ ^ a * ζ ^ b)) heq
    have h2 : ζ ^ (a + b) = ζ ^ a * ζ ^ b := pow_add ζ a b
    rw [h2]
    have hinv_a : (ζ ^ a)⁻¹ * ζ ^ a = 1 := inv_mul_cancel₀ ha0
    have hinv_b : (ζ ^ b)⁻¹ * ζ ^ b = 1 := inv_mul_cancel₀ hb0
    linear_combination -h1 + ζ ^ b * hinv_a - ζ ^ a * hinv_b
  rcases mul_eq_zero.mp hmul with h1 | h2
  · have hpow : ζ ^ (b - a) = 1 := by
      have hba : ζ ^ a * ζ ^ (b - a) = ζ ^ b := by
        rw [← pow_add, Nat.add_sub_cancel' (le_of_lt hab)]
      have h3 : ζ ^ a * (ζ ^ (b - a) - 1) = 0 := by linear_combination hba + h1
      exact sub_eq_zero.mp ((mul_eq_zero.mp h3).resolve_left ha0)
    have hdvd : N ∣ (b - a) := hζ.dvd_of_pow_eq_one (b - a) hpow
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega
  · have hpow : ζ ^ (a + b) = 1 := sub_eq_zero.mp h2
    have hdvd : N ∣ (a + b) := hζ.dvd_of_pow_eq_one (a + b) hpow
    have hle := Nat.le_of_dvd (by omega) hdvd
    omega

private lemma two_add_inv_injective {K : Type*} [Field K] {N d : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ N) (m : Fin d → ℕ)
    (hpos : ∀ i, 0 < m i) (hmono : StrictMono m) (hbound : ∀ i j, i < j → m i + m j < N) :
    Function.Injective (fun i : Fin d => (2 : K) + ζ ^ (m i) + (ζ ^ (m i))⁻¹) := by
  intro i j hij
  by_contra hne
  have heq : ζ ^ (m i) + (ζ ^ (m i))⁻¹ = ζ ^ (m j) + (ζ ^ (m j))⁻¹ := by
    linear_combination hij
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact add_inv_ne_of_lt hζ (hpos i) (hmono hlt) (hbound i j hlt) heq
  · exact add_inv_ne_of_lt hζ (hpos j) (hmono hgt) (hbound j i hgt) heq.symm

/-! ### Part 3: Chebyshev polynomial evaluation identities -/

private lemma eval_chebyshev_S_add_inv {K : Type*} [Field K] {t : K} (ht : t ≠ 0) :
    ∀ n : ℕ, (t - t⁻¹) * (Polynomial.Chebyshev.S K n).eval (t + t⁻¹) =
      t ^ (n + 1) - (t ^ (n + 1))⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp
    | 1 =>
      simp only [Nat.cast_one, Polynomial.Chebyshev.S_one, eval_X, one_add_one_eq_two]
      field_simp
      ring
    | k + 2 =>
      have hrec : Polynomial.Chebyshev.S K ((k + 2 : ℕ) : ℤ) =
          X * Polynomial.Chebyshev.S K ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.S K (k : ℤ) := by
        simp [Nat.cast_add]
      rw [hrec]
      simp only [eval_sub, eval_mul, eval_X]
      have ih1 := ih (k + 1) (by omega)
      have ih0 := ih k (by omega)
      have hstep :
          (t - t⁻¹) * ((t + t⁻¹) * (Polynomial.Chebyshev.S K ↑(k + 1)).eval (t + t⁻¹) -
            (Polynomial.Chebyshev.S K ↑k).eval (t + t⁻¹)) =
          (t + t⁻¹) * (t ^ (k + 2) - (t ^ (k + 2))⁻¹) - (t ^ (k + 1) - (t ^ (k + 1))⁻¹) := by
        linear_combination (t + t⁻¹) * ih1 - ih0
      rw [hstep]
      have hpow0 : t ^ (k + 1) ≠ 0 := pow_ne_zero _ ht
      have hpow1 : t ^ (k + 2) ≠ 0 := pow_ne_zero _ ht
      have hpow2 : t ^ (k + 3) ≠ 0 := pow_ne_zero _ ht
      field_simp
      ring

private lemma eval_chebyshev_C_add_inv {K : Type*} [Field K] {t : K} (ht : t ≠ 0) :
    ∀ n : ℕ, (Polynomial.Chebyshev.C K n).eval (t + t⁻¹) = t ^ n + (t ^ n)⁻¹ := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [Polynomial.Chebyshev.C_zero]
      ring
    | 1 =>
      simp [Polynomial.Chebyshev.C_one]
    | k + 2 =>
      have hrec : Polynomial.Chebyshev.C K ((k + 2 : ℕ) : ℤ) =
          X * Polynomial.Chebyshev.C K ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.C K (k : ℤ) := by
        simp [Nat.cast_add]
      rw [hrec]
      simp only [eval_sub, eval_mul, eval_X]
      rw [ih (k + 1) (by omega), ih k (by omega)]
      have hpow0 : t ^ k ≠ 0 := pow_ne_zero _ ht
      have hpow1 : t ^ (k + 1) ≠ 0 := pow_ne_zero _ ht
      have hpow2 : t ^ (k + 2) ≠ 0 := pow_ne_zero _ ht
      field_simp
      ring

/-! ### Part 4: Characteristic polynomial recursion lemmas -/

private lemma charmatrix_submatrix_castSucc {n : ℕ} (M : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ) :
    M.charmatrix.submatrix Fin.castSucc Fin.castSucc =
      (M.submatrix Fin.castSucc Fin.castSucc).charmatrix := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [Matrix.charmatrix_apply_eq]
  · have h' : i.castSucc ≠ j.castSucc := fun heq => h (Fin.castSucc_injective _ heq)
    simp [Matrix.charmatrix_apply_ne, h, h']

private lemma neg_one_pow_add_self (k : ℕ) : ((-1 : ℤ[X]) ^ (k + k)) = 1 := by
  rw [← two_mul, pow_mul]
  norm_num

private lemma neg_one_pow_succ_add (k : ℕ) : ((-1 : ℤ[X]) ^ ((k + 1) + k)) = -1 := by
  have h : (k + 1) + k = (k + k) + 1 := by omega
  rw [h, pow_succ, neg_one_pow_add_self]
  ring

private lemma neg_one_pow_add_succ (k : ℕ) : ((-1 : ℤ[X]) ^ (k + (k + 1))) = -1 := by
  rw [add_comm, neg_one_pow_succ_add]

private lemma charpoly_last_leaf {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ) (a b : ℤ)
    (hdiag : M (Fin.last (n + 1)) (Fin.last (n + 1)) = 2)
    (hrow : M (Fin.last (n + 1)) (Fin.castSucc (Fin.last n)) = -b)
    (hcol : M (Fin.castSucc (Fin.last n)) (Fin.last (n + 1)) = -a)
    (hzero : ∀ j : Fin n,
      M (Fin.last (n + 1)) j.castSucc.castSucc = 0 ∧
      M j.castSucc.castSucc (Fin.last (n + 1)) = 0) :
    M.charpoly =
      (X - 2) * (M.submatrix Fin.castSucc Fin.castSucc).charpoly -
      C (a * b) * (M.submatrix (Fin.castSucc ∘ Fin.castSucc)
        (Fin.castSucc ∘ Fin.castSucc)).charpoly := by
  unfold Matrix.charpoly
  rw [Matrix.det_succ_row M.charmatrix (Fin.last (n + 1))]
  rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
  have hsum0 : ∑ i : Fin n,
      (-1 : ℤ[X]) ^ ((Fin.last (n + 1) : Fin (n + 2)).val + i.castSucc.castSucc.val) *
      M.charmatrix (Fin.last (n + 1)) i.castSucc.castSucc *
      (M.charmatrix.submatrix (Fin.last (n + 1)).succAbove
        i.castSucc.castSucc.succAbove).det = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : (Fin.last (n + 1) : Fin (n + 2)) ≠ i.castSucc.castSucc := by
      intro heq
      have hv := congrArg Fin.val heq
      simp at hv
      omega
    rw [Matrix.charmatrix_apply_ne _ _ _ hne, (hzero i).1, map_zero, neg_zero, mul_zero, zero_mul]
  rw [hsum0, zero_add]
  have hterm_last :
      (-1 : ℤ[X]) ^ ((Fin.last (n + 1) : Fin (n + 2)).val + (Fin.last (n + 1) : Fin (n + 2)).val) *
      M.charmatrix (Fin.last (n + 1)) (Fin.last (n + 1)) *
      (M.charmatrix.submatrix (Fin.last (n + 1)).succAbove
        (Fin.last (n + 1)).succAbove).det =
      (X - 2) * (M.submatrix Fin.castSucc Fin.castSucc).charmatrix.det := by
    simp only [Fin.val_last, neg_one_pow_add_self, one_mul, Matrix.charmatrix_apply_eq, hdiag,
      map_ofNat, Fin.succAbove_last, charmatrix_submatrix_castSucc]
  rw [hterm_last]
  set S : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[X] :=
    M.charmatrix.submatrix (Fin.last (n + 1)).succAbove (Fin.castSucc (Fin.last n)).succAbove
  have hSdet : S.det = C a *
      (M.submatrix (Fin.castSucc ∘ Fin.castSucc)
        (Fin.castSucc ∘ Fin.castSucc)).charmatrix.det := by
    rw [Matrix.det_succ_column S (Fin.last n), Fin.sum_univ_castSucc]
    have hS0 : ∑ i : Fin n,
        (-1 : ℤ[X]) ^ (i.castSucc.val + (Fin.last n : Fin (n + 1)).val) *
        S i.castSucc (Fin.last n) *
        (S.submatrix i.castSucc.succAbove (Fin.last n).succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hsucc_last : (Fin.castSucc (Fin.last n)).succAbove (Fin.last n) = Fin.last (n + 1) := by
        ext
        simp [Fin.succAbove]
      have hne : i.castSucc.castSucc ≠ (Fin.last (n + 1) : Fin (n + 2)) := by
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
        omega
      have hSij : S i.castSucc (Fin.last n) = 0 := by
        simp only [S, Matrix.submatrix_apply, Fin.succAbove_last, hsucc_last,
          Matrix.charmatrix_apply_ne _ _ _ hne, (hzero i).2, map_zero, neg_zero]
      rw [hSij, mul_zero, zero_mul]
    rw [hS0, zero_add]
    have hsucc_last : (Fin.castSucc (Fin.last n)).succAbove (Fin.last n) = Fin.last (n + 1) := by
      ext
      simp [Fin.succAbove]
    have hne_col : Fin.castSucc (Fin.last n) ≠ (Fin.last (n + 1) : Fin (n + 2)) := by
      intro heq
      have hv := congrArg Fin.val heq
      simp at hv
    have hSlast : S (Fin.last n) (Fin.last n) = C a := by
      simp only [S, Matrix.submatrix_apply, Fin.succAbove_last, hsucc_last,
        Matrix.charmatrix_apply_ne _ _ _ hne_col, hcol, map_neg, neg_neg]
    have hsub : S.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
        (M.submatrix (Fin.castSucc ∘ Fin.castSucc)
          (Fin.castSucc ∘ Fin.castSucc)).charmatrix := by
      ext i j
      have h1 : (Fin.castSucc (Fin.last n)).succAbove j.castSucc = j.castSucc.castSucc := by
        ext
        simp [Fin.succAbove, Fin.lt_def]
      simp only [S, Matrix.submatrix_apply, Fin.succAbove_last, h1]
      by_cases h : i = j
      · subst h
        simp [Matrix.charmatrix_apply_eq]
      · have h' : i.castSucc.castSucc ≠ j.castSucc.castSucc := fun heq =>
          h (Fin.castSucc_injective _ (Fin.castSucc_injective _ heq))
        simp [Matrix.charmatrix_apply_ne, h, h']
    simp only [Fin.val_last, neg_one_pow_add_self, one_mul, hSlast, hsub]
  have hne_row : (Fin.last (n + 1) : Fin (n + 2)) ≠ Fin.castSucc (Fin.last n) := by
    intro heq
    have hv := congrArg Fin.val heq
    simp at hv
  have hMrow : M.charmatrix (Fin.last (n + 1)) (Fin.castSucc (Fin.last n)) = C b := by
    rw [Matrix.charmatrix_apply_ne _ _ _ hne_row, hrow, map_neg, neg_neg]
  change (-1 : ℤ[X]) ^ ((Fin.last (n + 1) : Fin (n + 2)).val + (Fin.castSucc (Fin.last n)).val) *
      M.charmatrix (Fin.last (n + 1)) (Fin.castSucc (Fin.last n)) * S.det +
      (X - 2) * (M.submatrix Fin.castSucc Fin.castSucc).charmatrix.det = _
  rw [Fin.val_last, Fin.val_castSucc, Fin.val_last, neg_one_pow_succ_add, hMrow, hSdet, map_mul]
  ring

/-! ### Part 5: Explicit characteristic polynomials for classical types A, B, C, D -/

private lemma A_submatrix_castSucc (n : ℕ) :
    (CartanMatrix.A (n + 1)).submatrix Fin.castSucc Fin.castSucc = CartanMatrix.A n := by
  ext i j
  simp [CartanMatrix.A, Matrix.submatrix_apply, Fin.ext_iff]

private lemma B_submatrix_castSucc (n : ℕ) :
    (CartanMatrix.B (n + 1)).submatrix Fin.castSucc Fin.castSucc = CartanMatrix.A n := by
  ext i j
  simp only [CartanMatrix.B, CartanMatrix.A, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.val_castSucc, Fin.ext_iff]
  have hj : j.val ≠ n := Nat.ne_of_lt j.isLt
  simp only [Nat.add_sub_cancel, hj, ↓reduceIte]
  split_ifs <;> omega

private lemma charpoly_A_recurrence (n : ℕ) :
    (CartanMatrix.A (n + 2)).charpoly =
      (X - 2) * (CartanMatrix.A (n + 1)).charpoly - (CartanMatrix.A n).charpoly := by
  have h := charpoly_last_leaf (CartanMatrix.A (n + 2)) 1 1
    (by simp [CartanMatrix.A])
    (by simp [CartanMatrix.A, Fin.ext_iff])
    (by simp [CartanMatrix.A, Fin.ext_iff])
    (fun j => by
      constructor <;>
      · simp only [CartanMatrix.A, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega)
  have h1 : (CartanMatrix.A (n + 2)).submatrix Fin.castSucc Fin.castSucc = CartanMatrix.A (n + 1) :=
    A_submatrix_castSucc (n + 1)
  have h2 : (CartanMatrix.A (n + 2)).submatrix
      (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc) = CartanMatrix.A n := by
    rw [← Matrix.submatrix_submatrix, h1, A_submatrix_castSucc]
  rw [h, h1, h2]
  simp

private lemma charpoly_A (n : ℕ) :
    (CartanMatrix.A n).charpoly = (Polynomial.Chebyshev.S ℤ n).comp (X - 2) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 =>
      simp [Matrix.charpoly]
    | 1 =>
      rw [CartanMatrix.A_one]
      simp [Matrix.charpoly, Matrix.charmatrix]
    | k + 2 =>
      rw [charpoly_A_recurrence, ih (k + 1) (by omega), ih k (by omega)]
      have hS : Polynomial.Chebyshev.S ℤ ((k + 2 : ℕ) : ℤ) =
          X * Polynomial.Chebyshev.S ℤ ((k + 1 : ℕ) : ℤ) - Polynomial.Chebyshev.S ℤ (k : ℤ) := by
        simp [Nat.cast_add]
      rw [hS, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.X_comp]

private lemma charpoly_B_recurrence (n : ℕ) :
    (CartanMatrix.B (n + 2)).charpoly =
      (X - 2) * (CartanMatrix.A (n + 1)).charpoly - 2 * (CartanMatrix.A n).charpoly := by
  have h := charpoly_last_leaf (CartanMatrix.B (n + 2)) 2 1
    (by simp [CartanMatrix.B])
    (by
      simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega)
    (by
      simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
      split_ifs <;> omega)
    (fun j => by
      constructor <;>
      · simp only [CartanMatrix.B, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega)
  have h1 : (CartanMatrix.B (n + 2)).submatrix Fin.castSucc Fin.castSucc = CartanMatrix.A (n + 1) :=
    B_submatrix_castSucc (n + 1)
  have h2 : (CartanMatrix.B (n + 2)).submatrix
      (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc) = CartanMatrix.A n := by
    rw [← Matrix.submatrix_submatrix, h1, A_submatrix_castSucc]
  rw [h, h1, h2]
  simp

private lemma charpoly_B (n : ℕ) :
    (CartanMatrix.B (n + 2)).charpoly = (Polynomial.Chebyshev.C ℤ ((n + 2 : ℕ) : ℤ)).comp (X - 2) := by
  rw [charpoly_B_recurrence, charpoly_A (n + 1), charpoly_A n]
  have hC : Polynomial.Chebyshev.C ℤ ((n + 2 : ℕ) : ℤ) =
      X * Polynomial.Chebyshev.S ℤ ((n + 1 : ℕ) : ℤ) - 2 * Polynomial.Chebyshev.S ℤ (n : ℤ) := by
    have h1 := Polynomial.Chebyshev.C_eq_S_sub_X_mul_S ℤ ((n + 2 : ℕ) : ℤ)
    have h2 := Polynomial.Chebyshev.S_add_two ℤ (n : ℤ)
    have hsub : ((n + 2 : ℕ) : ℤ) - 1 = ((n + 1 : ℕ) : ℤ) := by omega
    rw [hsub] at h1
    have hadd : (n : ℤ) + 2 = ((n + 2 : ℕ) : ℤ) := by omega
    have hadd1 : (n : ℤ) + 1 = ((n + 1 : ℕ) : ℤ) := by omega
    rw [hadd, hadd1] at h2
    linear_combination h1 + 2 * h2
  rw [hC, Polynomial.sub_comp, Polynomial.mul_comp, Polynomial.mul_comp, Polynomial.X_comp,
    Polynomial.ofNat_comp]
  norm_cast

private lemma charpoly_C (n : ℕ) :
    (CartanMatrix.C n).charpoly = (CartanMatrix.B n).charpoly := by
  rw [← CartanMatrix.B_transpose, Matrix.charpoly_transpose]

private lemma D_submatrix_castSucc (n : ℕ) :
    (CartanMatrix.D (n + 3)).submatrix Fin.castSucc Fin.castSucc = CartanMatrix.A (n + 2) := by
  ext i j
  simp only [CartanMatrix.D, CartanMatrix.A, Matrix.submatrix_apply, Matrix.of_apply,
    Fin.val_castSucc, Fin.ext_iff]
  split_ifs <;> omega

private lemma charpoly_D (n : ℕ) :
    (CartanMatrix.D (n + 3)).charpoly = (X - 2) * (CartanMatrix.B (n + 2)).charpoly := by
  set M := CartanMatrix.D (n + 3)
  have hD_rec : M.charpoly =
      (X - 2) * (CartanMatrix.A (n + 2)).charpoly - (X - 2) * (CartanMatrix.A n).charpoly := by
    unfold Matrix.charpoly
    rw [Matrix.det_succ_row M.charmatrix (Fin.last (n + 2))]
    rw [Fin.sum_univ_castSucc, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
    have hsum0 : ∑ i : Fin n,
        (-1 : ℤ[X]) ^ ((Fin.last (n + 2) : Fin (n + 3)).val + i.castSucc.castSucc.castSucc.val) *
        M.charmatrix (Fin.last (n + 2)) i.castSucc.castSucc.castSucc *
        (M.charmatrix.submatrix (Fin.last (n + 2)).succAbove
          i.castSucc.castSucc.castSucc.succAbove).det = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      have hne : (Fin.last (n + 2) : Fin (n + 3)) ≠ i.castSucc.castSucc.castSucc := by
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
        omega
      have hM0 : M (Fin.last (n + 2)) i.castSucc.castSucc.castSucc = 0 := by
        simp only [M, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, hM0, map_zero, neg_zero, mul_zero, zero_mul]
    rw [hsum0, zero_add]
    have hterm_n1 :
        (-1 : ℤ[X]) ^ ((Fin.last (n + 2) : Fin (n + 3)).val + (Fin.castSucc (Fin.last (n + 1))).val) *
        M.charmatrix (Fin.last (n + 2)) (Fin.castSucc (Fin.last (n + 1))) *
        (M.charmatrix.submatrix (Fin.last (n + 2)).succAbove
          (Fin.castSucc (Fin.last (n + 1))).succAbove).det = 0 := by
      have hne : (Fin.last (n + 2) : Fin (n + 3)) ≠ Fin.castSucc (Fin.last (n + 1)) := by
        intro heq
        have hv := congrArg Fin.val heq
        simp at hv
      have hM0 : M (Fin.last (n + 2)) (Fin.castSucc (Fin.last (n + 1))) = 0 := by
        simp only [M, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
        split_ifs <;> omega
      rw [Matrix.charmatrix_apply_ne _ _ _ hne, hM0, map_zero, neg_zero, mul_zero, zero_mul]
    rw [hterm_n1, add_zero]
    have hterm_last :
        (-1 : ℤ[X]) ^ ((Fin.last (n + 2) : Fin (n + 3)).val + (Fin.last (n + 2) : Fin (n + 3)).val) *
        M.charmatrix (Fin.last (n + 2)) (Fin.last (n + 2)) *
        (M.charmatrix.submatrix (Fin.last (n + 2)).succAbove
          (Fin.last (n + 2)).succAbove).det =
        (X - 2) * (CartanMatrix.A (n + 2)).charmatrix.det := by
      have hdiag : M (Fin.last (n + 2)) (Fin.last (n + 2)) = 2 := by
        simp [M, CartanMatrix.D]
      simp only [Fin.val_last, neg_one_pow_add_self, one_mul, Matrix.charmatrix_apply_eq, hdiag,
        map_ofNat, Fin.succAbove_last, charmatrix_submatrix_castSucc, M, D_submatrix_castSucc]
    rw [hterm_last]
    set jn : Fin (n + 3) := (Fin.last n).castSucc.castSucc
    set S : Matrix (Fin (n + 2)) (Fin (n + 2)) ℤ[X] :=
      M.charmatrix.submatrix (Fin.last (n + 2)).succAbove jn.succAbove
    have hjn_last : jn.succAbove (Fin.last (n + 1)) = Fin.last (n + 2) := by
      ext
      simp [jn, Fin.succAbove, Fin.lt_def]
    have hSdet : S.det = -(X - 2) * (CartanMatrix.A n).charmatrix.det := by
      rw [Matrix.det_succ_column S (Fin.last (n + 1)), Fin.sum_univ_castSucc, Fin.sum_univ_castSucc]
      have hS0 : ∑ i : Fin n,
          (-1 : ℤ[X]) ^ (i.castSucc.castSucc.val + (Fin.last (n + 1) : Fin (n + 2)).val) *
          S i.castSucc.castSucc (Fin.last (n + 1)) *
          (S.submatrix i.castSucc.castSucc.succAbove (Fin.last (n + 1)).succAbove).det = 0 := by
        refine Finset.sum_eq_zero fun i _ => ?_
        have hne : i.castSucc.castSucc.castSucc ≠ (Fin.last (n + 2) : Fin (n + 3)) := by
          intro heq
          have hv := congrArg Fin.val heq
          simp at hv
          omega
        have hM0 : M i.castSucc.castSucc.castSucc (Fin.last (n + 2)) = 0 := by
          simp only [M, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
          split_ifs <;> omega
        have hSij : S i.castSucc.castSucc (Fin.last (n + 1)) = 0 := by
          simp only [S, Matrix.submatrix_apply, Fin.succAbove_last, hjn_last,
            Matrix.charmatrix_apply_ne _ _ _ hne, hM0, map_zero, neg_zero]
        rw [hSij, mul_zero, zero_mul]
      rw [hS0, zero_add]
      have hS_last :
          (-1 : ℤ[X]) ^ ((Fin.last (n + 1) : Fin (n + 2)).val + (Fin.last (n + 1) : Fin (n + 2)).val) *
          S (Fin.last (n + 1)) (Fin.last (n + 1)) *
          (S.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove).det = 0 := by
        have hne : (Fin.last (n + 1)).castSucc ≠ (Fin.last (n + 2) : Fin (n + 3)) := by
          intro heq
          have hv := congrArg Fin.val heq
          simp at hv
        have hM0 : M (Fin.last (n + 1)).castSucc (Fin.last (n + 2)) = 0 := by
          simp only [M, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc, Fin.val_last]
          split_ifs <;> omega
        have hSij : S (Fin.last (n + 1)) (Fin.last (n + 1)) = 0 := by
          simp only [S, Matrix.submatrix_apply, Fin.succAbove_last, hjn_last,
            Matrix.charmatrix_apply_ne _ _ _ hne, hM0, map_zero, neg_zero]
        rw [hSij, mul_zero, zero_mul]
      rw [hS_last, add_zero]
      set in1 : Fin (n + 2) := (Fin.last n).castSucc
      have hSn : S in1 (Fin.last (n + 1)) = 1 := by
        have hne : in1.castSucc ≠ (Fin.last (n + 2) : Fin (n + 3)) := by
          intro heq
          have hv := congrArg Fin.val heq
          simp [in1] at hv
        have hM1 : M in1.castSucc (Fin.last (n + 2)) = -1 := by
          simp [M, in1, CartanMatrix.D, Fin.ext_iff]
        simp only [S, Matrix.submatrix_apply, Fin.succAbove_last, hjn_last,
          Matrix.charmatrix_apply_ne _ _ _ hne, hM1, map_neg, map_one, neg_neg]
      set T : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ[X] :=
        S.submatrix in1.succAbove (Fin.last (n + 1)).succAbove
      have hTdet : T.det = (X - 2) * (CartanMatrix.A n).charmatrix.det := by
        rw [Matrix.det_succ_row T (Fin.last n), Fin.sum_univ_castSucc]
        have hin1_last : in1.succAbove (Fin.last n) = Fin.last (n + 1) := by
          ext
          simp [in1, Fin.succAbove]
        have hjn_n1 : jn.succAbove (Fin.last n).castSucc = (Fin.last (n + 1)).castSucc := by
          ext
          simp [jn, Fin.succAbove]
        have hT0 : ∑ j : Fin n,
            (-1 : ℤ[X]) ^ ((Fin.last n : Fin (n + 1)).val + j.castSucc.val) *
            T (Fin.last n) j.castSucc *
            (T.submatrix (Fin.last n).succAbove j.castSucc.succAbove).det = 0 := by
          refine Finset.sum_eq_zero fun j _ => ?_
          have hjn_j : jn.succAbove j.castSucc.castSucc = j.castSucc.castSucc.castSucc := by
            ext
            simp [jn, Fin.succAbove, Fin.lt_def]
          have hne : (Fin.last (n + 1)).castSucc ≠ j.castSucc.castSucc.castSucc := by
            intro heq
            have hv := congrArg Fin.val heq
            simp at hv
            omega
          have hM0 : M (Fin.last (n + 1)).castSucc j.castSucc.castSucc.castSucc = 0 := by
            simp only [M, CartanMatrix.D, Matrix.of_apply, Fin.ext_iff, Fin.val_castSucc,
              Fin.val_last]
            split_ifs <;> omega
          have hTij : T (Fin.last n) j.castSucc = 0 := by
            simp only [T, S, Matrix.submatrix_apply, Fin.succAbove_last, hin1_last, hjn_j,
              Matrix.charmatrix_apply_ne _ _ _ hne, hM0, map_zero, neg_zero]
          rw [hTij, mul_zero, zero_mul]
        rw [hT0, zero_add]
        have hTlast : T (Fin.last n) (Fin.last n) = X - 2 := by
          have hdiag : M (Fin.last (n + 1)).castSucc (Fin.last (n + 1)).castSucc = 2 := by
            simp [M, CartanMatrix.D]
          simp only [T, S, Matrix.submatrix_apply, Fin.succAbove_last, hin1_last, hjn_n1,
            Matrix.charmatrix_apply_eq, hdiag, map_ofNat]
        have hTsub : T.submatrix (Fin.last n).succAbove (Fin.last n).succAbove =
            (CartanMatrix.A n).charmatrix := by
          ext i j
          have hi : in1.succAbove i.castSucc = i.castSucc.castSucc := by
            ext
            simp [in1, Fin.succAbove, Fin.lt_def]
          have hj : jn.succAbove j.castSucc.castSucc = j.castSucc.castSucc.castSucc := by
            ext
            simp [jn, Fin.succAbove, Fin.lt_def]
          simp only [T, S, Matrix.submatrix_apply, Fin.succAbove_last, hi, hj]
          by_cases h : i = j
          · subst h
            have hM2 : M i.castSucc.castSucc.castSucc i.castSucc.castSucc.castSucc = 2 := by
              simp [M, CartanMatrix.D]
            simp [Matrix.charmatrix_apply_eq, hM2, CartanMatrix.A]
          · have h' : i.castSucc.castSucc.castSucc ≠ j.castSucc.castSucc.castSucc := fun heq =>
              h (Fin.castSucc_injective _ (Fin.castSucc_injective _ (Fin.castSucc_injective _ heq)))
            have hMij : M i.castSucc.castSucc.castSucc j.castSucc.castSucc.castSucc =
                CartanMatrix.A n i j := by
              simp only [M, CartanMatrix.D, CartanMatrix.A, Matrix.of_apply, Fin.ext_iff,
                Fin.val_castSucc]
              split_ifs <;> omega
            simp [Matrix.charmatrix_apply_ne, h, h', hMij]
        simp only [Fin.val_last, neg_one_pow_add_self, one_mul, hTlast, hTsub]
      change (-1 : ℤ[X]) ^ (in1.val + (Fin.last (n + 1) : Fin (n + 2)).val) *
        S in1 (Fin.last (n + 1)) * T.det = _
      rw [hSn, hTdet]
      simp only [in1, Fin.val_castSucc, Fin.val_last, neg_one_pow_add_succ]
      ring
    have hne_jn : (Fin.last (n + 2) : Fin (n + 3)) ≠ jn := by
      intro heq
      have hv := congrArg Fin.val heq
      simp [jn] at hv
    have hMjn : M.charmatrix (Fin.last (n + 2)) jn = 1 := by
      have hM1 : M (Fin.last (n + 2)) jn = -1 := by
        simp [M, jn, CartanMatrix.D, Fin.ext_iff]
      rw [Matrix.charmatrix_apply_ne _ _ _ hne_jn, hM1, map_neg, map_one, neg_neg]
    have hsign : (-1 : ℤ[X]) ^ ((Fin.last (n + 2) : Fin (n + 3)).val + jn.val) = 1 := by
      have hv : (Fin.last (n + 2) : Fin (n + 3)).val + jn.val = (n + 1) + (n + 1) := by
        simp [jn]
        omega
      rw [hv, neg_one_pow_add_self]
    change (-1 : ℤ[X]) ^ ((Fin.last (n + 2) : Fin (n + 3)).val + jn.val) *
      M.charmatrix (Fin.last (n + 2)) jn * S.det +
      (X - 2) * (CartanMatrix.A (n + 2)).charmatrix.det = _
    rw [hsign, hMjn, hSdet]
    ring
  rw [hD_rec, charpoly_A_recurrence n, charpoly_B_recurrence n]
  ring

/-! ### Part 6: Explicit characteristic polynomials for exceptional types G₂, F₄, E₆, E₇, E₈ -/

private lemma charpoly_G₂ :
    CartanMatrix.G₂.charpoly = (X - 2) ^ 2 - 3 := by
  unfold Matrix.charpoly
  rw [Matrix.det_fin_two]
  simp [CartanMatrix.G₂, Matrix.charmatrix]
  ring

private lemma charpoly_F₄ :
    CartanMatrix.F₄.charpoly = (X - 2) ^ 4 - 4 * (X - 2) ^ 2 + 1 := by
  have hleaf := charpoly_last_leaf CartanMatrix.F₄ 1 1
    (by decide) (by decide) (by decide) (fun j => by fin_cases j <;> decide)
  have h3 : (CartanMatrix.F₄.submatrix Fin.castSucc Fin.castSucc).charpoly =
      (X - 2) ^ 3 - 3 * (X - 2) := by
    unfold Matrix.charpoly
    rw [Matrix.det_fin_three]
    simp [CartanMatrix.F₄, Matrix.charmatrix, Fin.castSucc]
    ring
  have h2 : (CartanMatrix.F₄.submatrix (Fin.castSucc ∘ Fin.castSucc)
      (Fin.castSucc ∘ Fin.castSucc)).charpoly = (X - 2) ^ 2 - 1 := by
    unfold Matrix.charpoly
    rw [Matrix.det_fin_two]
    simp [CartanMatrix.F₄, Matrix.charmatrix, Fin.castSucc]
    ring
  rw [hleaf, h3, h2]
  simp
  ring

private def E₅ : Matrix (Fin 5) (Fin 5) ℤ :=
  CartanMatrix.E₆.submatrix Fin.castSucc Fin.castSucc

private def E₄ : Matrix (Fin 4) (Fin 4) ℤ :=
  E₅.submatrix Fin.castSucc Fin.castSucc

private def E₃ : Matrix (Fin 3) (Fin 3) ℤ :=
  E₄.submatrix Fin.castSucc Fin.castSucc

private lemma charpoly_E₃ : E₃.charpoly = (X - 2) ^ 3 - (X - 2) := by
  unfold Matrix.charpoly
  rw [Matrix.det_fin_three]
  simp [E₃, E₄, E₅, CartanMatrix.E₆, Matrix.charmatrix, Fin.castSucc]
  ring

private lemma charpoly_E₄ : E₄.charpoly = (X - 2) ^ 4 - 3 * (X - 2) ^ 2 + 1 := by
  let σ : Fin 4 ≃ Fin 4 := (Equiv.swap (1 : Fin 4) 2).trans (Equiv.swap (2 : Fin 4) 3)
  have hE₄ : Matrix.reindex σ σ E₄ = CartanMatrix.A 4 := by
    ext i j
    fin_cases i <;> fin_cases j <;> decide
  have hch : E₄.charpoly = (CartanMatrix.A 4).charpoly := by
    rw [← hE₄, Matrix.charpoly_reindex]
  rw [hch, charpoly_A 4]
  have hS4 : Polynomial.Chebyshev.S ℤ ((4 : ℕ) : ℤ) = X ^ 4 - 3 * X ^ 2 + 1 := by
    have h2 := Polynomial.Chebyshev.S_two ℤ
    have h3 : Polynomial.Chebyshev.S ℤ 3 = X * Polynomial.Chebyshev.S ℤ 2 - Polynomial.Chebyshev.S ℤ 1 := by
      simpa using Polynomial.Chebyshev.S_add_two ℤ 1
    have h4 : Polynomial.Chebyshev.S ℤ 4 = X * Polynomial.Chebyshev.S ℤ 3 - Polynomial.Chebyshev.S ℤ 2 := by
      simpa using Polynomial.Chebyshev.S_add_two ℤ 2
    rw [Nat.cast_ofNat, h4, h3, h2, Polynomial.Chebyshev.S_one]
    ring
  rw [hS4]
  simp [Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp]

private lemma charpoly_E₅ : E₅.charpoly = (X - 2) ^ 5 - 4 * (X - 2) ^ 3 + 2 * (X - 2) := by
  have hleaf := charpoly_last_leaf E₅ 1 1
    (by decide) (by decide) (by decide) (fun j => by fin_cases j <;> decide)
  have h1 : E₅.submatrix Fin.castSucc Fin.castSucc = E₄ := rfl
  have h2 : E₅.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc) = E₃ := rfl
  rw [hleaf, h1, h2, charpoly_E₄, charpoly_E₃]
  set z : ℤ[X] := X - 2
  simp only [mul_one, map_one, one_mul]
  ring

private lemma charpoly_E₆ :
    CartanMatrix.E₆.charpoly = (X - 1) * (X - 3) * ((X - 2) ^ 4 - 4 * (X - 2) ^ 2 + 1) := by
  have hleaf := charpoly_last_leaf CartanMatrix.E₆ 1 1
    (by decide) (by decide) (by decide) (fun j => by fin_cases j <;> decide)
  have h1 : CartanMatrix.E₆.submatrix Fin.castSucc Fin.castSucc = E₅ := rfl
  have h2 : CartanMatrix.E₆.submatrix (Fin.castSucc ∘ Fin.castSucc)
      (Fin.castSucc ∘ Fin.castSucc) = E₄ := rfl
  rw [hleaf, h1, h2, charpoly_E₅, charpoly_E₄]
  have h13 : (X - 1 : ℤ[X]) * (X - 3) = (X - 2) ^ 2 - 1 := by ring
  rw [h13]
  set z : ℤ[X] := X - 2
  simp only [mul_one, map_one, one_mul]
  ring

private lemma E₇_sub_E₆ :
    CartanMatrix.E₇.submatrix Fin.castSucc Fin.castSucc = CartanMatrix.E₆ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma charpoly_E₇ :
    CartanMatrix.E₇.charpoly =
      (X - 2) * ((X - 2) ^ 6 - 6 * (X - 2) ^ 4 + 9 * (X - 2) ^ 2 - 3) := by
  have hleaf := charpoly_last_leaf CartanMatrix.E₇ 1 1
    (by decide) (by decide) (by decide) (fun j => by fin_cases j <;> decide)
  have h2 : CartanMatrix.E₇.submatrix (Fin.castSucc ∘ Fin.castSucc)
      (Fin.castSucc ∘ Fin.castSucc) = E₅ := by
    rw [← Matrix.submatrix_submatrix, E₇_sub_E₆]
    rfl
  rw [hleaf, E₇_sub_E₆, h2, charpoly_E₆, charpoly_E₅]
  have h13 : (X - 1 : ℤ[X]) * (X - 3) = (X - 2) ^ 2 - 1 := by ring
  rw [h13]
  set z : ℤ[X] := X - 2
  simp only [mul_one, map_one, one_mul]
  ring

private lemma E₈_sub_E₇ :
    CartanMatrix.E₈.submatrix Fin.castSucc Fin.castSucc = CartanMatrix.E₇ := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private lemma E₈_diag_last : CartanMatrix.E₈ (Fin.last 7) (Fin.last 7) = 2 := by
  decide

private lemma E₈_row_last : CartanMatrix.E₈ (Fin.last 7) (Fin.castSucc (Fin.last 6)) = -1 := by
  decide

private lemma E₈_col_last : CartanMatrix.E₈ (Fin.castSucc (Fin.last 6)) (Fin.last 7) = -1 := by
  decide

private lemma E₈_zero_last (j : Fin 6) :
    CartanMatrix.E₈ (Fin.last 7) j.castSucc.castSucc = 0 ∧
    CartanMatrix.E₈ j.castSucc.castSucc (Fin.last 7) = 0 := by
  fin_cases j <;> decide

private lemma poly_E₈_id {R : Type*} [CommRing R] (z : R) :
    z * (z * (z ^ 6 - 6 * z ^ 4 + 9 * z ^ 2 - 3)) -
      (z ^ 2 - 1) * (z ^ 4 - 4 * z ^ 2 + 1) =
    z ^ 8 - 7 * z ^ 6 + 14 * z ^ 4 - 8 * z ^ 2 + 1 := by
  ring

set_option maxRecDepth 2000 in
private lemma charpoly_E₈_aux (M : Matrix (Fin 8) (Fin 8) ℤ)
    (h1 : M.submatrix Fin.castSucc Fin.castSucc = CartanMatrix.E₇)
    (h2 : M.submatrix (Fin.castSucc ∘ Fin.castSucc) (Fin.castSucc ∘ Fin.castSucc) = CartanMatrix.E₆)
    (hd : M (Fin.last 7) (Fin.last 7) = 2)
    (hr : M (Fin.last 7) (Fin.castSucc (Fin.last 6)) = -1)
    (hc : M (Fin.castSucc (Fin.last 6)) (Fin.last 7) = -1)
    (hz : ∀ j : Fin 6, M (Fin.last 7) j.castSucc.castSucc = 0 ∧
      M j.castSucc.castSucc (Fin.last 7) = 0) :
    M.charpoly =
      (X - 2) ^ 8 - 7 * (X - 2) ^ 6 + 14 * (X - 2) ^ 4 - 8 * (X - 2) ^ 2 + 1 := by
  have hleaf := charpoly_last_leaf M 1 1 hd hr hc hz
  rw [hleaf, h1, h2, charpoly_E₇, charpoly_E₆]
  have h13 : (X - 1 : ℤ[X]) * (X - 3) = (X - 2) ^ 2 - 1 := by ring
  rw [h13]
  simp only [mul_one, map_one, one_mul]
  exact poly_E₈_id (X - 2 : ℤ[X])

private lemma E₈_sub_E₆ :
    CartanMatrix.E₈.submatrix (Fin.castSucc ∘ Fin.castSucc)
      (Fin.castSucc ∘ Fin.castSucc) = CartanMatrix.E₆ := by
  rw [← Matrix.submatrix_submatrix, E₈_sub_E₇, E₇_sub_E₆]

private lemma charpoly_E₈ :
    CartanMatrix.E₈.charpoly =
      (X - 2) ^ 8 - 7 * (X - 2) ^ 6 + 14 * (X - 2) ^ 4 - 8 * (X - 2) ^ 2 + 1 :=
  charpoly_E₈_aux CartanMatrix.E₈ E₈_sub_E₇ E₈_sub_E₆
    E₈_diag_last E₈_row_last E₈_col_last E₈_zero_last

/-! ### Part 7: Cyclotomic splitting for all 9 Cartan matrix types -/

private lemma splits_A (n : ℕ) (hn : 1 ≤ n)
    (K : Type) [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (2 * (n + 1))) :
    ((CartanMatrix.A n).charpoly.map (Int.castRingHom K)).Splits := by
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  let p : K[X] := (CartanMatrix.A n).charpoly.map (Int.castRingHom K)
  have hmonic : p.Monic := (Matrix.charpoly_monic _).map _
  have hdeg : p.natDegree = n := by
    rw [Polynomial.Monic.natDegree_map (Matrix.charpoly_monic _), Matrix.charpoly_natDegree_eq_dim]
    simp
  refine splits_of_roots_fin hmonic.ne_zero hdeg
    (fun i : Fin n => (2 : K) + ζ ^ (i.val + 1) + (ζ ^ (i.val + 1))⁻¹) ?_ ?_
  · exact two_add_inv_injective hζ (fun i : Fin n => i.val + 1)
      (fun i => by omega)
      (fun i j hij => by
        show i.val + 1 < j.val + 1
        have : i.val < j.val := hij
        omega)
      (fun i j hij => by
        show (i.val + 1) + (j.val + 1) < 2 * (n + 1)
        have hi := i.isLt
        have hj := j.isLt
        omega)
  · intro i
    show p.eval ((2 : K) + ζ ^ (i.val + 1) + (ζ ^ (i.val + 1))⁻¹) = 0
    have hp_eq : p = (Polynomial.Chebyshev.S K n).comp (X - 2) := by
      dsimp [p]
      rw [charpoly_A, Polynomial.map_comp, Polynomial.Chebyshev.map_S,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]
    rw [hp_eq, Polynomial.eval_comp]
    have hsub : (X - 2 : K[X]).eval ((2 : K) + ζ ^ (i.val + 1) + (ζ ^ (i.val + 1))⁻¹) =
        ζ ^ (i.val + 1) + (ζ ^ (i.val + 1))⁻¹ := by
      simp
      ring
    rw [hsub]
    set t : K := ζ ^ (i.val + 1)
    have ht0 : t ≠ 0 := pow_ne_zero _ hζ0
    have hmul := eval_chebyshev_S_add_inv ht0 n
    have ht_pow : t ^ (n + 1) = (t ^ (n + 1))⁻¹ := by
      have hsq : (t ^ (n + 1)) ^ 2 = 1 := by
        dsimp [t]
        rw [← pow_mul, ← pow_mul]
        have heq : (i.val + 1) * ((n + 1) * 2) = (2 * (n + 1)) * (i.val + 1) := by ring
        rw [heq, pow_mul, hζ.pow_eq_one, one_pow]
      have hpow0 : t ^ (n + 1) ≠ 0 := pow_ne_zero _ ht0
      apply mul_right_cancel₀ hpow0
      rw [inv_mul_cancel₀ hpow0, ← sq, hsq]
    have hzero_rhs : t ^ (n + 1) - (t ^ (n + 1))⁻¹ = 0 := sub_eq_zero.mpr ht_pow
    rw [hzero_rhs] at hmul
    have hdiff : t - t⁻¹ ≠ 0 := by
      intro hzero
      have hsq : t ^ 2 = 1 := by
        have h1 : t = t⁻¹ := sub_eq_zero.mp hzero
        calc t ^ 2 = t * t := sq t
          _ = t * t⁻¹ := by rw [← h1]
          _ = 1 := mul_inv_cancel₀ ht0
      have hpow : ζ ^ (2 * (i.val + 1)) = 1 := by
        dsimp [t] at hsq
        rw [← pow_mul, mul_comm (i.val + 1) 2] at hsq
        exact hsq
      have hdvd : 2 * (n + 1) ∣ 2 * (i.val + 1) := hζ.dvd_of_pow_eq_one _ hpow
      have hle := Nat.le_of_dvd (by omega) hdvd
      have hi := i.isLt
      omega
    exact (mul_eq_zero.mp hmul).resolve_left hdiff

private lemma splits_B (n : ℕ) (hn : 2 ≤ n)
    (K : Type) [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (4 * n)) :
    ((CartanMatrix.B n).charpoly.map (Int.castRingHom K)).Splits := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have hm : m + 2 = 2 + m := by omega
  have hζ0 : ζ ≠ 0 := hζ.ne_zero (by omega)
  let p : K[X] := (CartanMatrix.B (2 + m)).charpoly.map (Int.castRingHom K)
  have hmonic : p.Monic := (Matrix.charpoly_monic _).map _
  have hdeg : p.natDegree = 2 + m := by
    rw [Polynomial.Monic.natDegree_map (Matrix.charpoly_monic _), Matrix.charpoly_natDegree_eq_dim]
    simp
  refine splits_of_roots_fin hmonic.ne_zero hdeg
    (fun i : Fin (2 + m) => (2 : K) + ζ ^ (2 * i.val + 1) + (ζ ^ (2 * i.val + 1))⁻¹) ?_ ?_
  · exact two_add_inv_injective hζ (fun i : Fin (2 + m) => 2 * i.val + 1)
      (fun i => by omega)
      (fun i j hij => by
        show 2 * i.val + 1 < 2 * j.val + 1
        have : i.val < j.val := hij
        omega)
      (fun i j hij => by
        show (2 * i.val + 1) + (2 * j.val + 1) < 4 * (2 + m)
        have hi := i.isLt
        have hj := j.isLt
        have : i.val < j.val := hij
        omega)
  · intro i
    show p.eval ((2 : K) + ζ ^ (2 * i.val + 1) + (ζ ^ (2 * i.val + 1))⁻¹) = 0
    have hB : (CartanMatrix.B (2 + m)).charpoly =
        (Polynomial.Chebyshev.C ℤ ((2 + m : ℕ) : ℤ)).comp (X - 2) := by
      rw [← hm]
      exact charpoly_B m
    have hp_eq : p = (Polynomial.Chebyshev.C K ((2 + m : ℕ) : ℤ)).comp (X - 2) := by
      dsimp [p]
      rw [hB, Polynomial.map_comp, Polynomial.Chebyshev.map_C,
        Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]
      push_cast
      rfl
    rw [hp_eq, Polynomial.eval_comp]
    have hsub : (X - 2 : K[X]).eval ((2 : K) + ζ ^ (2 * i.val + 1) + (ζ ^ (2 * i.val + 1))⁻¹) =
        ζ ^ (2 * i.val + 1) + (ζ ^ (2 * i.val + 1))⁻¹ := by
      simp
      ring
    rw [hsub]
    set t : K := ζ ^ (2 * i.val + 1)
    have ht0 : t ≠ 0 := pow_ne_zero _ hζ0
    rw [eval_chebyshev_C_add_inv ht0 (2 + m)]
    have hhalf : ζ ^ (2 * (2 + m)) = -1 := by
      have hsq : (ζ ^ (2 * (2 + m))) ^ 2 = 1 := by
        rw [← pow_mul]
        have heq : 2 * (2 + m) * 2 = 4 * (2 + m) := by ring
        rw [heq, hζ.pow_eq_one]
      have hne1 : ζ ^ (2 * (2 + m)) ≠ 1 := by
        intro h1
        have hdvd := hζ.dvd_of_pow_eq_one _ h1
        have hle := Nat.le_of_dvd (by omega) hdvd
        omega
      rcases sq_eq_one_iff.mp hsq with h1 | hneg
      · exact absurd h1 hne1
      · exact hneg
    have htsq : (t ^ (2 + m)) ^ 2 = -1 := by
      dsimp [t]
      rw [← pow_mul, ← pow_mul]
      have heq : (2 * i.val + 1) * ((2 + m) * 2) = 2 * (2 + m) * (2 * i.val + 1) := by ring
      rw [heq, pow_mul, hhalf]
      exact Odd.neg_one_pow ⟨i.val, rfl⟩
    have hpow0 : t ^ (2 + m) ≠ 0 := pow_ne_zero _ ht0
    apply mul_right_cancel₀ hpow0
    rw [zero_mul, add_mul, inv_mul_cancel₀ hpow0, ← sq, htsq, neg_add_cancel]

private lemma splits_C (n : ℕ) (hn : 3 ≤ n)
    (K : Type) [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (4 * n)) :
    ((CartanMatrix.C n).charpoly.map (Int.castRingHom K)).Splits := by
  rw [charpoly_C]
  exact splits_B n (by omega) K hζ

private lemma splits_D (n : ℕ) (hn : 4 ≤ n)
    (K : Type) [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ (4 * (n - 1))) :
    ((CartanMatrix.D n).charpoly.map (Int.castRingHom K)).Splits := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hn
  have h1 : 4 + m = (m + 1) + 3 := by omega
  have h2 : 4 + m - 1 = (m + 1) + 2 := by omega
  rw [h2] at hζ
  rw [h1, charpoly_D (m + 1), Polynomial.map_mul]
  refine Polynomial.Splits.mul ?_ ?_
  · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]
    exact Polynomial.Splits.X_sub_C _
  · exact splits_B ((m + 1) + 2) (by omega) K hζ

/-! ### Cyclotomic root identities for exceptional types G₂, F₄, E₆, E₇, E₈ -/

private lemma prim_root_12_eq {K : Type*} [Field K] {t : K} (ht : IsPrimitiveRoot t 12) :
    t ^ 4 - t ^ 2 + 1 = 0 := by
  have h6 : t ^ 6 = -1 := by
    have hsq : (t ^ 6) ^ 2 = 1 := by
      rw [← pow_mul]
      exact ht.pow_eq_one
    have hne : t ^ 6 ≠ 1 := fun h1 => by
      have := Nat.le_of_dvd (by omega) (ht.dvd_of_pow_eq_one 6 h1)
      omega
    exact (sq_eq_one_iff.mp hsq).resolve_left hne
  have hfac : (t ^ 2 + 1) * (t ^ 4 - t ^ 2 + 1) = 0 := by
    linear_combination h6
  have hne2 : t ^ 2 + 1 ≠ 0 := by
    intro h0
    have ht2 : t ^ 2 = -1 := eq_neg_of_add_eq_zero_left h0
    have ht4 : t ^ 4 = 1 := by
      calc t ^ 4 = (t ^ 2) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [ht2]
        _ = 1 := by norm_num
    have := Nat.le_of_dvd (by omega) (ht.dvd_of_pow_eq_one 4 ht4)
    omega
  exact (mul_eq_zero.mp hfac).resolve_left hne2

private lemma prim_root_24_eq {K : Type*} [Field K] {t : K} (ht : IsPrimitiveRoot t 24) :
    t ^ 8 - t ^ 4 + 1 = 0 := by
  have h12 : t ^ 12 = -1 := by
    have hsq : (t ^ 12) ^ 2 = 1 := by
      rw [← pow_mul]
      exact ht.pow_eq_one
    have hne : t ^ 12 ≠ 1 := fun h1 => by
      have := Nat.le_of_dvd (by omega) (ht.dvd_of_pow_eq_one 12 h1)
      omega
    exact (sq_eq_one_iff.mp hsq).resolve_left hne
  have hfac : (t ^ 4 + 1) * (t ^ 8 - t ^ 4 + 1) = 0 := by
    linear_combination h12
  have hne4 : t ^ 4 + 1 ≠ 0 := by
    intro h0
    have ht4 : t ^ 4 = -1 := eq_neg_of_add_eq_zero_left h0
    have ht8 : t ^ 8 = 1 := by
      calc t ^ 8 = (t ^ 4) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [ht4]
        _ = 1 := by norm_num
    have := Nat.le_of_dvd (by omega) (ht.dvd_of_pow_eq_one 8 ht8)
    omega
  exact (mul_eq_zero.mp hfac).resolve_left hne4

private lemma prim_root_36_eq {K : Type*} [Field K] {t : K} (ht : IsPrimitiveRoot t 36) :
    t ^ 12 - t ^ 6 + 1 = 0 := by
  have h18 : t ^ 18 = -1 := by
    have hsq : (t ^ 18) ^ 2 = 1 := by
      rw [← pow_mul]
      exact ht.pow_eq_one
    have hne : t ^ 18 ≠ 1 := fun h1 => by
      have := Nat.le_of_dvd (by omega) (ht.dvd_of_pow_eq_one 18 h1)
      omega
    exact (sq_eq_one_iff.mp hsq).resolve_left hne
  have hfac : (t ^ 6 + 1) * (t ^ 12 - t ^ 6 + 1) = 0 := by
    linear_combination h18
  have hne6 : t ^ 6 + 1 ≠ 0 := by
    intro h0
    have ht6 : t ^ 6 = -1 := eq_neg_of_add_eq_zero_left h0
    have ht12 : t ^ 12 = 1 := by
      calc t ^ 12 = (t ^ 6) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [ht6]
        _ = 1 := by norm_num
    have := Nat.le_of_dvd (by omega) (ht.dvd_of_pow_eq_one 12 ht12)
    omega
  exact (mul_eq_zero.mp hfac).resolve_left hne6

private lemma prim_root_60_eq {K : Type*} [Field K] {t : K} (ht : IsPrimitiveRoot t 60) :
    t ^ 16 + t ^ 14 - t ^ 10 - t ^ 8 - t ^ 6 + t ^ 2 + 1 = 0 := by
  have h30 : t ^ 30 = -1 := by
    have hsq : (t ^ 30) ^ 2 = 1 := by
      rw [← pow_mul]
      exact ht.pow_eq_one
    have hne : t ^ 30 ≠ 1 := fun h1 => by
      have := Nat.le_of_dvd (by omega) (ht.dvd_of_pow_eq_one 30 h1)
      omega
    exact (sq_eq_one_iff.mp hsq).resolve_left hne
  have h20 : t ^ 20 - t ^ 10 + 1 = 0 := by
    have hfac : (t ^ 10 + 1) * (t ^ 20 - t ^ 10 + 1) = 0 := by
      linear_combination h30
    have hne10 : t ^ 10 + 1 ≠ 0 := by
      intro h0
      have ht10 : t ^ 10 = -1 := eq_neg_of_add_eq_zero_left h0
      have ht20 : t ^ 20 = 1 := by
        calc t ^ 20 = (t ^ 10) ^ 2 := by ring
          _ = (-1) ^ 2 := by rw [ht10]
          _ = 1 := by norm_num
      have := Nat.le_of_dvd (by omega) (ht.dvd_of_pow_eq_one 20 ht20)
      omega
    exact (mul_eq_zero.mp hfac).resolve_left hne10
  have hfac2 : (t ^ 4 - t ^ 2 + 1) * (t ^ 16 + t ^ 14 - t ^ 10 - t ^ 8 - t ^ 6 + t ^ 2 + 1) = 0 := by
    linear_combination h20
  have hne4 : t ^ 4 - t ^ 2 + 1 ≠ 0 := by
    intro h0
    have ht6 : t ^ 6 = -1 := by
      linear_combination (t ^ 2 + 1) * h0
    have ht12 : t ^ 12 = 1 := by
      calc t ^ 12 = (t ^ 6) ^ 2 := by ring
        _ = (-1) ^ 2 := by rw [ht6]
        _ = 1 := by norm_num
    have := Nat.le_of_dvd (by omega) (ht.dvd_of_pow_eq_one 12 ht12)
    omega
  exact (mul_eq_zero.mp hfac2).resolve_left hne4

private lemma splits_G₂ (K : Type) [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 12) :
    (CartanMatrix.G₂.charpoly.map (Int.castRingHom K)).Splits := by
  let p : K[X] := CartanMatrix.G₂.charpoly.map (Int.castRingHom K)
  have hmonic : p.Monic := (Matrix.charpoly_monic _).map _
  have hdeg : p.natDegree = 2 := by
    rw [Polynomial.Monic.natDegree_map (Matrix.charpoly_monic _), Matrix.charpoly_natDegree_eq_dim]
    simp
  let exps : Fin 2 → ℕ := ![1, 5]
  refine splits_of_roots_fin hmonic.ne_zero hdeg
    (fun i : Fin 2 => (2 : K) + ζ ^ (exps i) + (ζ ^ (exps i))⁻¹) ?_ ?_
  · exact two_add_inv_injective hζ exps
      (fun i => by fin_cases i <;> decide)
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [exps])
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [exps])
  · intro i
    have hcop : Nat.Coprime (exps i) 12 := by fin_cases i <;> decide
    set t : K := ζ ^ (exps i)
    have ht : IsPrimitiveRoot t 12 := hζ.pow_of_coprime (exps i) hcop
    have ht0 : t ≠ 0 := ht.ne_zero (by omega)
    have hrel := prim_root_12_eq ht
    show p.eval ((2 : K) + t + t⁻¹) = 0
    have hp : p = (X - 2) ^ 2 - 3 := by
      dsimp [p]
      rw [charpoly_G₂]
      simp
    rw [hp]
    simp only [eval_sub, eval_pow, eval_X, eval_ofNat]
    have hsimp : (2 + t + t⁻¹ - 2) ^ 2 - 3 = (t ^ 4 - t ^ 2 + 1) / t ^ 2 := by
      have h2 : (2 : K) + t + t⁻¹ - 2 = t + t⁻¹ := by ring
      rw [h2]
      field_simp
      ring
    rw [hsimp, hrel, zero_div]

private lemma splits_F₄ (K : Type) [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 24) :
    (CartanMatrix.F₄.charpoly.map (Int.castRingHom K)).Splits := by
  let p : K[X] := CartanMatrix.F₄.charpoly.map (Int.castRingHom K)
  have hmonic : p.Monic := (Matrix.charpoly_monic _).map _
  have hdeg : p.natDegree = 4 := by
    rw [Polynomial.Monic.natDegree_map (Matrix.charpoly_monic _), Matrix.charpoly_natDegree_eq_dim]
    simp
  let exps : Fin 4 → ℕ := ![1, 5, 7, 11]
  refine splits_of_roots_fin hmonic.ne_zero hdeg
    (fun i : Fin 4 => (2 : K) + ζ ^ (exps i) + (ζ ^ (exps i))⁻¹) ?_ ?_
  · exact two_add_inv_injective hζ exps
      (fun i => by fin_cases i <;> decide)
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [exps])
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [exps])
  · intro i
    have hcop : Nat.Coprime (exps i) 24 := by fin_cases i <;> decide
    set t : K := ζ ^ (exps i)
    have ht : IsPrimitiveRoot t 24 := hζ.pow_of_coprime (exps i) hcop
    have ht0 : t ≠ 0 := ht.ne_zero (by omega)
    have hrel := prim_root_24_eq ht
    show p.eval ((2 : K) + t + t⁻¹) = 0
    have hp : p = (X - 2) ^ 4 - 4 * (X - 2) ^ 2 + 1 := by
      dsimp [p]
      rw [charpoly_F₄]
      simp
    rw [hp]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
    have hsimp : (2 + t + t⁻¹ - 2) ^ 4 - 4 * (2 + t + t⁻¹ - 2) ^ 2 + 1 =
        (t ^ 8 - t ^ 4 + 1) / t ^ 4 := by
      have h2 : (2 : K) + t + t⁻¹ - 2 = t + t⁻¹ := by ring
      rw [h2]
      field_simp
      ring
    rw [hsimp, hrel, zero_div]

private lemma splits_E₆ (K : Type) [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 24) :
    (CartanMatrix.E₆.charpoly.map (Int.castRingHom K)).Splits := by
  have hE₆ : CartanMatrix.E₆.charpoly = (X - 1) * (X - 3) * CartanMatrix.F₄.charpoly := by
    rw [charpoly_E₆, charpoly_F₄]
  rw [hE₆, Polynomial.map_mul, Polynomial.map_mul]
  refine Polynomial.Splits.mul (Polynomial.Splits.mul ?_ ?_) (splits_F₄ K hζ)
  · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_one]
    exact Polynomial.Splits.X_sub_C _
  · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]
    exact Polynomial.Splits.X_sub_C _

private lemma splits_E₇ (K : Type) [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 36) :
    (CartanMatrix.E₇.charpoly.map (Int.castRingHom K)).Splits := by
  rw [charpoly_E₇, Polynomial.map_mul]
  refine Polynomial.Splits.mul ?_ ?_
  · simp only [Polynomial.map_sub, Polynomial.map_X, Polynomial.map_ofNat]
    exact Polynomial.Splits.X_sub_C _
  · let q : K[X] := (X - 2) ^ 6 - 6 * (X - 2) ^ 4 + 9 * (X - 2) ^ 2 - 3
    have hq_eq : (((X - 2) ^ 6 - 6 * (X - 2) ^ 4 + 9 * (X - 2) ^ 2 - 3 : ℤ[X]).map
        (Int.castRingHom K)) = q := by
      simp [q]
    rw [hq_eq]
    have hq_monic : q.Monic := by
      have hcomp : q = (X ^ 6 - 6 * X ^ 4 + 9 * X ^ 2 - 3 : K[X]).comp (X - C 2) := by
        simp [q, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
          Polynomial.C_ofNat]
      rw [hcomp]
      have h1 : (X ^ 6 - 6 * X ^ 4 + 9 * X ^ 2 - 3 : K[X]).Monic := by
        have hlt : (-6 * X ^ 4 + 9 * X ^ 2 - 3 : K[X]).degree < (X ^ 6 : K[X]).degree := by
          compute_degree!
        have heq : (X ^ 6 - 6 * X ^ 4 + 9 * X ^ 2 - 3 : K[X]) =
            X ^ 6 + (-6 * X ^ 4 + 9 * X ^ 2 - 3) := by ring
        rw [heq]
        exact (Polynomial.monic_X_pow 6).add_of_left hlt
      exact h1.comp (Polynomial.monic_X_sub_C 2) (by
        rw [Polynomial.natDegree_X_sub_C]
        exact one_ne_zero)
    have hq_deg : q.natDegree = 6 := by
      have hcomp : q = (X ^ 6 - 6 * X ^ 4 + 9 * X ^ 2 - 3 : K[X]).comp (X - C 2) := by
        simp [q, Polynomial.sub_comp, Polynomial.add_comp, Polynomial.mul_comp, Polynomial.pow_comp,
          Polynomial.C_ofNat]
      rw [hcomp, Polynomial.natDegree_comp]
      have hd1 : (X ^ 6 - 6 * X ^ 4 + 9 * X ^ 2 - 3 : K[X]).natDegree = 6 := by
        compute_degree!
      have hd2 : (X - C 2 : K[X]).natDegree = 1 := Polynomial.natDegree_X_sub_C 2
      rw [hd1, hd2, mul_one]
    let exps : Fin 6 → ℕ := ![1, 5, 7, 11, 13, 17]
    refine splits_of_roots_fin hq_monic.ne_zero hq_deg
      (fun i : Fin 6 => (2 : K) + ζ ^ (exps i) + (ζ ^ (exps i))⁻¹) ?_ ?_
    · exact two_add_inv_injective hζ exps
        (fun i => by fin_cases i <;> decide)
        (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [exps])
        (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [exps])
    · intro i
      have hcop : Nat.Coprime (exps i) 36 := by fin_cases i <;> decide
      set t : K := ζ ^ (exps i)
      have ht : IsPrimitiveRoot t 36 := hζ.pow_of_coprime (exps i) hcop
      have ht0 : t ≠ 0 := ht.ne_zero (by omega)
      have hrel := prim_root_36_eq ht
      show q.eval ((2 : K) + t + t⁻¹) = 0
      dsimp [q]
      simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat]
      have hsimp : (2 + t + t⁻¹ - 2) ^ 6 - 6 * (2 + t + t⁻¹ - 2) ^ 4 +
          9 * (2 + t + t⁻¹ - 2) ^ 2 - 3 = (t ^ 12 - t ^ 6 + 1) / t ^ 6 := by
        have h2 : (2 : K) + t + t⁻¹ - 2 = t + t⁻¹ := by ring
        rw [h2]
        field_simp
        ring
      rw [hsimp, hrel, zero_div]

private lemma splits_E₈ (K : Type) [Field K] {ζ : K} (hζ : IsPrimitiveRoot ζ 60) :
    (CartanMatrix.E₈.charpoly.map (Int.castRingHom K)).Splits := by
  let p : K[X] := CartanMatrix.E₈.charpoly.map (Int.castRingHom K)
  have hmonic : p.Monic := (Matrix.charpoly_monic _).map _
  have hdeg : p.natDegree = 8 := by
    rw [Polynomial.Monic.natDegree_map (Matrix.charpoly_monic _), Matrix.charpoly_natDegree_eq_dim]
    simp
  let exps : Fin 8 → ℕ := ![1, 7, 11, 13, 17, 19, 23, 29]
  refine splits_of_roots_fin hmonic.ne_zero hdeg
    (fun i : Fin 8 => (2 : K) + ζ ^ (exps i) + (ζ ^ (exps i))⁻¹) ?_ ?_
  · exact two_add_inv_injective hζ exps
      (fun i => by fin_cases i <;> decide)
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [exps])
      (fun i j hij => by fin_cases i <;> fin_cases j <;> simp_all [exps])
  · intro i
    have hcop : Nat.Coprime (exps i) 60 := by fin_cases i <;> decide
    set t : K := ζ ^ (exps i)
    have ht : IsPrimitiveRoot t 60 := hζ.pow_of_coprime (exps i) hcop
    have ht0 : t ≠ 0 := ht.ne_zero (by omega)
    have hrel := prim_root_60_eq ht
    show p.eval ((2 : K) + t + t⁻¹) = 0
    have hp : p = (X - 2) ^ 8 - 7 * (X - 2) ^ 6 + 14 * (X - 2) ^ 4 - 8 * (X - 2) ^ 2 + 1 := by
      dsimp [p]
      rw [charpoly_E₈]
      simp
    rw [hp]
    simp only [eval_add, eval_sub, eval_mul, eval_pow, eval_X, eval_ofNat, eval_one]
    have hsimp : (2 + t + t⁻¹ - 2) ^ 8 - 7 * (2 + t + t⁻¹ - 2) ^ 6 +
        14 * (2 + t + t⁻¹ - 2) ^ 4 - 8 * (2 + t + t⁻¹ - 2) ^ 2 + 1 =
        (t ^ 16 + t ^ 14 - t ^ 10 - t ^ 8 - t ^ 6 + t ^ 2 + 1) / t ^ 8 := by
      have h2 : (2 : K) + t + t⁻¹ - 2 = t + t⁻¹ := by ring
      rw [h2]
      field_simp
      ring
    rw [hsimp, hrel, zero_div]

end OMA_mo_368211_Proof

theorem OMA.solution : type_of% @OMA.S_mo_368211.main := by
  intro t g _ hgf
  cases t with
  | A n hn =>
    have : NeZero (2 * (n + 1)) := ⟨by omega⟩
    exact OMA_mo_368211_Proof.abelian_gal_of_splits_prim_root (2 * (n + 1))
      (Matrix.charpoly_monic _) hgf (fun K _ _ hζ => OMA_mo_368211_Proof.splits_A n hn K hζ)
  | B n hn =>
    have : NeZero (4 * n) := ⟨by omega⟩
    exact OMA_mo_368211_Proof.abelian_gal_of_splits_prim_root (4 * n)
      (Matrix.charpoly_monic _) hgf (fun K _ _ hζ => OMA_mo_368211_Proof.splits_B n hn K hζ)
  | C n hn =>
    have : NeZero (4 * n) := ⟨by omega⟩
    exact OMA_mo_368211_Proof.abelian_gal_of_splits_prim_root (4 * n)
      (Matrix.charpoly_monic _) hgf (fun K _ _ hζ => OMA_mo_368211_Proof.splits_C n hn K hζ)
  | D n hn =>
    have : NeZero (4 * (n - 1)) := ⟨by omega⟩
    exact OMA_mo_368211_Proof.abelian_gal_of_splits_prim_root (4 * (n - 1))
      (Matrix.charpoly_monic _) hgf (fun K _ _ hζ => OMA_mo_368211_Proof.splits_D n hn K hζ)
  | E₆ =>
    exact OMA_mo_368211_Proof.abelian_gal_of_splits_prim_root 24
      (Matrix.charpoly_monic _) hgf (fun K _ _ hζ => OMA_mo_368211_Proof.splits_E₆ K hζ)
  | E₇ =>
    exact OMA_mo_368211_Proof.abelian_gal_of_splits_prim_root 36
      (Matrix.charpoly_monic _) hgf (fun K _ _ hζ => OMA_mo_368211_Proof.splits_E₇ K hζ)
  | E₈ =>
    exact OMA_mo_368211_Proof.abelian_gal_of_splits_prim_root 60
      (Matrix.charpoly_monic _) hgf (fun K _ _ hζ => OMA_mo_368211_Proof.splits_E₈ K hζ)
  | F₄ =>
    exact OMA_mo_368211_Proof.abelian_gal_of_splits_prim_root 24
      (Matrix.charpoly_monic _) hgf (fun K _ _ hζ => OMA_mo_368211_Proof.splits_F₄ K hζ)
  | G₂ =>
    exact OMA_mo_368211_Proof.abelian_gal_of_splits_prim_root 12
      (Matrix.charpoly_monic _) hgf (fun K _ _ hζ => OMA_mo_368211_Proof.splits_G₂ K hζ)
