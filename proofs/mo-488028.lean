import OMAStatements.S_mo_488028

namespace OMA.S_mo_488028_Proof

open OMA.S_mo_488028 Polynomial

-- ============================================================================
-- Section 1: Explicit multilinear form over any CommRing R
-- ============================================================================

private def dtR {R : Type*} [CommRing R] (u0 v0 u1 v1 : R) : R :=
  u0 * (-v1) - u1 * (-v0)

/-- Coefficients of `(a₀ t - b₀)(a₁ t - b₁)(a₂ t - b₂)` as `(c₀, c₁, c₂, c₃)`. -/
private def poly3 {R : Type*} [CommRing R] (a0 b0 a1 b1 a2 b2 : R) : Fin 4 → R
  | 0 => -(b0 * b1 * b2)
  | 1 => a0 * b1 * b2 + b0 * a1 * b2 + b0 * b1 * a2
  | 2 => -(a0 * a1 * b2 + a0 * b1 * a2 + b0 * a1 * a2)
  | 3 => a0 * a1 * a2

private def det4R {R : Type*} [CommRing R] (c0 c1 c2 c3 : Fin 4 → R) : R :=
  c0 0 * (c1 1 * (c2 2 * c3 3 - c2 3 * c3 2) - c1 2 * (c2 1 * c3 3 - c2 3 * c3 1) + c1 3 * (c2 1 * c3 2 - c2 2 * c3 1)) -
  c0 1 * (c1 0 * (c2 2 * c3 3 - c2 3 * c3 2) - c1 2 * (c2 0 * c3 3 - c2 3 * c3 0) + c1 3 * (c2 0 * c3 2 - c2 2 * c3 0)) +
  c0 2 * (c1 0 * (c2 1 * c3 3 - c2 3 * c3 1) - c1 1 * (c2 0 * c3 3 - c2 3 * c3 0) + c1 3 * (c2 0 * c3 1 - c2 1 * c3 0)) -
  c0 3 * (c1 0 * (c2 1 * c3 2 - c2 2 * c3 1) - c1 1 * (c2 0 * c3 2 - c2 2 * c3 0) + c1 2 * (c2 0 * c3 1 - c2 1 * c3 0))

/-- Index the 12 off-diagonal pairs `(i, j)` (`i ≠ j`) by `Fin 12`:
    0:(0,1), 1:(1,0), 2:(0,2), 3:(2,0), 4:(0,3), 5:(3,0),
    6:(1,2), 7:(2,1), 8:(1,3), 9:(3,1), 10:(2,3), 11:(3,2). -/
private def F_ring {R : Type*} [CommRing R] (x : Fin 12 → R × R) : R :=
  let u := fun k => (x k).1
  let v := fun k => (x k).2
  let d := fun a b => dtR (u a) (v a) (u b) (v b)
  let c0 := poly3 (u 0) (v 0) (u 2) (v 2) (u 4) (v 4)
  let c1 := poly3 (u 1) (v 1) (u 6) (v 6) (u 8) (v 8)
  let c2 := poly3 (u 3) (v 3) (u 7) (v 7) (u 10) (v 10)
  let c3 := poly3 (u 5) (v 5) (u 9) (v 9) (u 11) (v 11)
  let ct0 := poly3 (u 1) (v 1) (u 3) (v 3) (u 5) (v 5)
  let ct1 := poly3 (u 0) (v 0) (u 7) (v 7) (u 9) (v 9)
  let ct2 := poly3 (u 2) (v 2) (u 6) (v 6) (u 11) (v 11)
  let ct3 := poly3 (u 4) (v 4) (u 8) (v 8) (u 10) (v 10)
  let dA := det4R c0 c1 c2 c3
  let dAt := det4R ct0 ct1 ct2 ct3
  let t1 := -(d 1 2 * d 0 3) * -(d 7 8 * d 6 9) * -(d 4 11 * d 5 10)
  let t2 := -(d 1 2 * d 0 3) * (d 6 10 * d 7 11) * -(d 4 9 * d 5 8)
  let t3 := -(d 1 4 * d 0 5) * -(d 7 8 * d 6 9) * (d 2 10 * d 3 11)
  let t4 := -(d 1 4 * d 0 5) * -(d 2 7 * d 3 6) * -(d 8 11 * d 9 10)
  let t5 := -(d 3 4 * d 2 5) * (d 0 6 * d 1 7) * -(d 8 11 * d 9 10)
  let t6 := -(d 3 4 * d 2 5) * (d 0 8 * d 1 9) * (d 6 10 * d 7 11)
  let t7 := (d 0 6 * d 1 7) * (d 2 10 * d 3 11) * -(d 4 9 * d 5 8)
  let t8 := (d 0 8 * d 1 9) * -(d 2 7 * d 3 6) * -(d 4 11 * d 5 10)
  let t9 := -((d 0 10 * d 1 11) * (d 6 4 * d 7 5) * -(d 3 8 * d 2 9))
  let t10 := -((-(d 0 11 * d 1 10)) * (-(d 6 5 * d 7 4)) * (d 3 9 * d 2 8))
  dA + dAt - (t1 + t2 + t3 + t4 + t5 + t6 + t7 + t8 + t9 + t10)

-- ============================================================================
-- Section 2: Basis verification over ℤ via 8 fast kernel `decide` chunks (512 each)
-- ============================================================================

private def basisVec (b : Fin 12 → Bool) : Fin 12 → ℤ × ℤ :=
  fun k => if b k then (1, 0) else (0, 1)

private def checkAllBits : ℕ → (Fin 12 → Bool) → Bool
  | 0, b => decide (F_ring (basisVec b) = 0)
  | n + 1, b =>
    if h : n < 12 then
      checkAllBits n (Function.update b ⟨n, h⟩ false) &&
      checkAllBits n (Function.update b ⟨n, h⟩ true)
    else false

private lemma checkAllBits_spec :
    ∀ (m : ℕ), m ≤ 12 → ∀ (b : Fin 12 → Bool),
      checkAllBits m b = true →
      ∀ b' : Fin 12 → Bool, (∀ i : Fin 12, m ≤ i.val → b' i = b i) →
        F_ring (basisVec b') = 0 := by
  intro m
  induction m with
  | zero =>
    intro _ b hb b' hagree
    have heq : b' = b := funext fun i => hagree i (Nat.zero_le _)
    rw [heq]
    exact of_decide_eq_true hb
  | succ k ih =>
    intro hm b hb b' hagree
    have hk : k < 12 := by omega
    simp only [checkAllBits, hk, ↓reduceDIte, Bool.and_eq_true] at hb
    cases hbk : b' ⟨k, hk⟩
    · refine ih (by omega) (Function.update b ⟨k, hk⟩ false) hb.1 b' fun i hi => ?_
      by_cases hik : i = ⟨k, hk⟩
      · subst hik; simp [hbk]
      · have hgt : k + 1 ≤ i.val := by
          have : i.val ≠ k := fun h => hik (Fin.ext h)
          omega
        simp [hik, hagree i hgt]
    · refine ih (by omega) (Function.update b ⟨k, hk⟩ true) hb.2 b' fun i hi => ?_
      by_cases hik : i = ⟨k, hk⟩
      · subst hik; simp [hbk]
      · have hgt : k + 1 ≤ i.val := by
          have : i.val ≠ k := fun h => hik (Fin.ext h)
          omega
        simp [hik, hagree i hgt]

private def top3 (b9 b10 b11 : Bool) : Fin 12 → Bool := fun i =>
  if i.val = 9 then b9 else if i.val = 10 then b10 else if i.val = 11 then b11 else false

private lemma chunk_000 : checkAllBits 9 (top3 false false false) = true := by decide
private lemma chunk_001 : checkAllBits 9 (top3 false false true) = true := by decide
private lemma chunk_010 : checkAllBits 9 (top3 false true false) = true := by decide
private lemma chunk_011 : checkAllBits 9 (top3 false true true) = true := by decide
private lemma chunk_100 : checkAllBits 9 (top3 true false false) = true := by decide
private lemma chunk_101 : checkAllBits 9 (top3 true false true) = true := by decide
private lemma chunk_110 : checkAllBits 9 (top3 true true false) = true := by decide
private lemma chunk_111 : checkAllBits 9 (top3 true true true) = true := by decide

private lemma F_ring_basis_int (b : Fin 12 → Bool) :
    F_ring (basisVec b) = 0 := by
  have hchk : checkAllBits 9 (top3 (b 9) (b 10) (b 11)) = true := by
    cases b 9 <;> cases b 10 <;> cases b 11
    · exact chunk_000
    · exact chunk_001
    · exact chunk_010
    · exact chunk_011
    · exact chunk_100
    · exact chunk_101
    · exact chunk_110
    · exact chunk_111
  refine checkAllBits_spec 9 (by omega) (top3 (b 9) (b 10) (b 11)) hchk b fun i hi => ?_
  have hcases : i = 9 ∨ i = 10 ∨ i = 11 := by
    have := i.isLt
    rcases (show i.val = 9 ∨ i.val = 10 ∨ i.val = 11 by omega) with h | h | h
    · left; exact Fin.ext h
    · right; left; exact Fin.ext h
    · right; right; exact Fin.ext h
  rcases hcases with rfl | rfl | rfl <;> rfl

private lemma F_ring_basis_complex (b : Fin 12 → Bool) :
    F_ring (fun k : Fin 12 => if b k then ((1 : ℂ), (0 : ℂ)) else (0, 1)) = 0 := by
  have hmap : ∀ (f : Fin 12 → ℤ × ℤ),
      F_ring (fun k => (((f k).1 : ℂ), ((f k).2 : ℂ))) = ((F_ring f : ℤ) : ℂ) := by
    intro f
    unfold F_ring det4R poly3 dtR
    push_cast
    rfl
  have hpt : (fun k : Fin 12 => if b k then ((1 : ℂ), (0 : ℂ)) else (0, 1)) =
      fun k => (((basisVec b k).1 : ℂ), ((basisVec b k).2 : ℂ)) := by
    funext k; unfold basisVec; cases b k <;> simp
  rw [hpt, hmap, F_ring_basis_int b, Int.cast_zero]

-- ============================================================================
-- Section 3: Multilinearity of F_ring in all 12 pairs (u_k, v_k)
-- ============================================================================

private lemma dtR_lin_left (u v u1 v1 : ℂ) :
    dtR u v u1 v1 = u * dtR 1 0 u1 v1 + v * dtR 0 1 u1 v1 := by
  unfold dtR; ring

private lemma dtR_lin_right (u0 v0 u v : ℂ) :
    dtR u0 v0 u v = u * dtR u0 v0 1 0 + v * dtR u0 v0 0 1 := by
  unfold dtR; ring

private lemma poly3_lin0 (u v a1 b1 a2 b2 : ℂ) :
    poly3 u v a1 b1 a2 b2 =
      fun j => u * poly3 1 0 a1 b1 a2 b2 j + v * poly3 0 1 a1 b1 a2 b2 j := by
  funext j; fin_cases j <;> simp [poly3] <;> ring

private lemma poly3_lin1 (a0 b0 u v a2 b2 : ℂ) :
    poly3 a0 b0 u v a2 b2 =
      fun j => u * poly3 a0 b0 1 0 a2 b2 j + v * poly3 a0 b0 0 1 a2 b2 j := by
  funext j; fin_cases j <;> simp [poly3] <;> ring

private lemma poly3_lin2 (a0 b0 a1 b1 u v : ℂ) :
    poly3 a0 b0 a1 b1 u v =
      fun j => u * poly3 a0 b0 a1 b1 1 0 j + v * poly3 a0 b0 a1 b1 0 1 j := by
  funext j; fin_cases j <;> simp [poly3] <;> ring

private lemma det4R_lin0 (u v : ℂ) (p q c1 c2 c3 : Fin 4 → ℂ) :
    det4R (fun j => u * p j + v * q j) c1 c2 c3 =
      u * det4R p c1 c2 c3 + v * det4R q c1 c2 c3 := by
  unfold det4R; ring

private lemma det4R_lin1 (u v : ℂ) (c0 p q c2 c3 : Fin 4 → ℂ) :
    det4R c0 (fun j => u * p j + v * q j) c2 c3 =
      u * det4R c0 p c2 c3 + v * det4R c0 q c2 c3 := by
  unfold det4R; ring

private lemma det4R_lin2 (u v : ℂ) (c0 c1 p q c3 : Fin 4 → ℂ) :
    det4R c0 c1 (fun j => u * p j + v * q j) c3 =
      u * det4R c0 c1 p c3 + v * det4R c0 c1 q c3 := by
  unfold det4R; ring

private lemma det4R_lin3 (u v : ℂ) (c0 c1 c2 p q : Fin 4 → ℂ) :
    det4R c0 c1 c2 (fun j => u * p j + v * q j) =
      u * det4R c0 c1 c2 p + v * det4R c0 c1 c2 q := by
  unfold det4R; ring

private lemma F_ring_linear (k : Fin 12) (x : Fin 12 → ℂ × ℂ) (u v : ℂ) :
    F_ring (Function.update x k (u, v)) =
      u * F_ring (Function.update x k (1, 0)) + v * F_ring (Function.update x k (0, 1)) := by
  fin_cases k <;>
  · dsimp only [F_ring]
    simp only [Function.update_apply, Fin.ext_iff]
    norm_num
    try rw [poly3_lin0 u v]
    try rw [poly3_lin0 u v]
    try rw [poly3_lin1 _ _ u v]
    try rw [poly3_lin1 _ _ u v]
    try rw [poly3_lin2 _ _ _ _ u v]
    try rw [poly3_lin2 _ _ _ _ u v]
    try rw [det4R_lin0]
    try rw [det4R_lin1]
    try rw [det4R_lin2]
    try rw [det4R_lin3]
    try simp only [dtR_lin_left u v]
    try simp only [dtR_lin_right _ _ u v]
    ring

private lemma F_ring_eq_zero_complex (x : Fin 12 → ℂ × ℂ) : F_ring x = 0 := by
  have hgen : ∀ (m : ℕ), m ≤ 12 →
      ∀ (y : Fin 12 → ℂ × ℂ),
        (∀ i : Fin 12, m ≤ i.val → y i = (1, 0) ∨ y i = (0, 1)) →
        F_ring y = 0 := by
    intro m
    induction m with
    | zero =>
      intro _ y hy
      let b : Fin 12 → Bool := fun i => decide (y i = (1, 0))
      have heq : y = fun k => if b k then ((1 : ℂ), (0 : ℂ)) else (0, 1) := by
        funext i
        rcases hy i (Nat.zero_le _) with h1 | h2
        · simp [b, h1]
        · simp [b, h2]
      rw [heq]
      exact F_ring_basis_complex b
    | succ k ih =>
      intro hm y hy
      have hk : k < 12 := by omega
      let idx : Fin 12 := ⟨k, hk⟩
      have hupd : y = Function.update y idx ((y idx).1, (y idx).2) := by
        ext i <;> by_cases hi : i = idx <;> simp [hi]
      rw [hupd, F_ring_linear idx y (y idx).1 (y idx).2]
      have h1 : F_ring (Function.update y idx (1, 0)) = 0 := by
        refine ih (by omega) _ fun i hi => ?_
        by_cases hix : i = idx
        · subst hix; left; simp
        · have hgt : k + 1 ≤ i.val := by
            have : i.val ≠ k := fun h => hix (Fin.ext h)
            omega
          rw [Function.update_of_ne hix]
          exact hy i hgt
      have h2 : F_ring (Function.update y idx (0, 1)) = 0 := by
        refine ih (by omega) _ fun i hi => ?_
        by_cases hix : i = idx
        · subst hix; right; simp
        · have hgt : k + 1 ≤ i.val := by
            have : i.val ≠ k := fun h => hix (Fin.ext h)
            omega
          rw [Function.update_of_ne hix]
          exact hy i hgt
      rw [h1, h2]; ring
  exact hgen 12 le_rfl x (fun i hi => by omega)

-- ============================================================================
-- Section 4: Bridge to OMA.S_mo_488028.main
-- ============================================================================

private lemma poly3_eq_coeff (a0 b0 a1 b1 a2 b2 : ℂ) (k : Fin 4) :
    ((C a0 * X - C b0) * (C a1 * X - C b1) * (C a2 * X - C b2)).coeff k =
      poly3 a0 b0 a1 b1 a2 b2 k := by
  have hexp : (C a0 * X - C b0) * (C a1 * X - C b1) * (C a2 * X - C b2) =
      C (poly3 a0 b0 a1 b1 a2 b2 0) +
      C (poly3 a0 b0 a1 b1 a2 b2 1) * X +
      C (poly3 a0 b0 a1 b1 a2 b2 2) * X ^ 2 +
      C (poly3 a0 b0 a1 b1 a2 b2 3) * X ^ 3 := by
    simp only [poly3, map_neg, map_add, map_mul]
    ring
  rw [hexp]
  fin_cases k <;>
    simp [coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]

private def pack (u v : Fin 4 → Fin 4 → ℂ) : Fin 12 → ℂ × ℂ
  | 0 => (u 0 1, v 0 1)
  | 1 => (u 1 0, v 1 0)
  | 2 => (u 0 2, v 0 2)
  | 3 => (u 2 0, v 2 0)
  | 4 => (u 0 3, v 0 3)
  | 5 => (u 3 0, v 3 0)
  | 6 => (u 1 2, v 1 2)
  | 7 => (u 2 1, v 2 1)
  | 8 => (u 1 3, v 1 3)
  | 9 => (u 3 1, v 3 1)
  | 10 => (u 2 3, v 2 3)
  | 11 => (u 3 2, v 3 2)

private lemma det_fin4_eq (M : Matrix (Fin 4) (Fin 4) ℂ) :
    M.det = det4R (fun k => M k 0) (fun k => M k 1) (fun k => M k 2) (fun k => M k 3) := by
  rw [Matrix.det_succ_column_zero]
  simp only [Fin.sum_univ_four, Fin.val_zero, Fin.val_one, Fin.val_two,
    show (3 : Fin 4).val = 3 from rfl,
    Matrix.submatrix_apply, Matrix.det_fin_three,
    show Fin.succ (0 : Fin 3) = (1 : Fin 4) by decide,
    show Fin.succ (1 : Fin 3) = (2 : Fin 4) by decide,
    show Fin.succ (2 : Fin 3) = (3 : Fin 4) by decide,
    show Fin.succAbove (0 : Fin 4) 0 = 1 by decide,
    show Fin.succAbove (0 : Fin 4) 1 = 2 by decide,
    show Fin.succAbove (0 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (1 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (1 : Fin 4) 1 = 2 by decide,
    show Fin.succAbove (1 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (2 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (2 : Fin 4) 1 = 1 by decide,
    show Fin.succAbove (2 : Fin 4) 2 = 3 by decide,
    show Fin.succAbove (3 : Fin 4) 0 = 0 by decide,
    show Fin.succAbove (3 : Fin 4) 1 = 1 by decide,
    show Fin.succAbove (3 : Fin 4) 2 = 2 by decide]
  unfold det4R
  ring

private lemma det_A_eq (u v : Fin 4 → Fin 4 → ℂ) :
    (A u v).det =
      det4R
        (poly3 (u 0 1) (v 0 1) (u 0 2) (v 0 2) (u 0 3) (v 0 3))
        (poly3 (u 1 0) (v 1 0) (u 1 2) (v 1 2) (u 1 3) (v 1 3))
        (poly3 (u 2 0) (v 2 0) (u 2 1) (v 2 1) (u 2 3) (v 2 3))
        (poly3 (u 3 0) (v 3 0) (u 3 1) (v 3 1) (u 3 2) (v 3 2)) := by
  rw [det_fin4_eq]
  congr 1
  · funext k
    have hpp : pp u v 0 = lin u v 0 1 * lin u v 0 2 * lin u v 0 3 := by
      simp [pp, Fin.prod_univ_four, mul_assoc]
    simp only [A, Matrix.of_apply, hpp, lin]
    exact poly3_eq_coeff _ _ _ _ _ _ k
  · funext k
    have hpp : pp u v 1 = lin u v 1 0 * lin u v 1 2 * lin u v 1 3 := by
      simp [pp, Fin.prod_univ_four, mul_assoc]
    simp only [A, Matrix.of_apply, hpp, lin]
    exact poly3_eq_coeff _ _ _ _ _ _ k
  · funext k
    have hpp : pp u v 2 = lin u v 2 0 * lin u v 2 1 * lin u v 2 3 := by
      simp [pp, Fin.prod_univ_four, mul_assoc]
    simp only [A, Matrix.of_apply, hpp, lin]
    exact poly3_eq_coeff _ _ _ _ _ _ k
  · funext k
    have hpp : pp u v 3 = lin u v 3 0 * lin u v 3 1 * lin u v 3 2 := by
      simp [pp, Fin.prod_univ_four, mul_assoc]
    simp only [A, Matrix.of_apply, hpp, lin]
    exact poly3_eq_coeff _ _ _ _ _ _ k

private lemma det_At_eq (u v : Fin 4 → Fin 4 → ℂ) :
    (At u v).det =
      det4R
        (poly3 (u 1 0) (v 1 0) (u 2 0) (v 2 0) (u 3 0) (v 3 0))
        (poly3 (u 0 1) (v 0 1) (u 2 1) (v 2 1) (u 3 1) (v 3 1))
        (poly3 (u 0 2) (v 0 2) (u 1 2) (v 1 2) (u 3 2) (v 3 2))
        (poly3 (u 0 3) (v 0 3) (u 1 3) (v 1 3) (u 2 3) (v 2 3)) := by
  rw [det_fin4_eq]
  congr 1
  · funext k
    have hpt : pt u v 0 = lin u v 1 0 * lin u v 2 0 * lin u v 3 0 := by
      simp [pt, Fin.prod_univ_four, mul_assoc]
    simp only [At, Matrix.of_apply, hpt, lin]
    exact poly3_eq_coeff _ _ _ _ _ _ k
  · funext k
    have hpt : pt u v 1 = lin u v 0 1 * lin u v 2 1 * lin u v 3 1 := by
      simp [pt, Fin.prod_univ_four, mul_assoc]
    simp only [At, Matrix.of_apply, hpt, lin]
    exact poly3_eq_coeff _ _ _ _ _ _ k
  · funext k
    have hpt : pt u v 2 = lin u v 0 2 * lin u v 1 2 * lin u v 3 2 := by
      simp [pt, Fin.prod_univ_four, mul_assoc]
    simp only [At, Matrix.of_apply, hpt, lin]
    exact poly3_eq_coeff _ _ _ _ _ _ k
  · funext k
    have hpt : pt u v 3 = lin u v 0 3 * lin u v 1 3 * lin u v 2 3 := by
      simp [pt, Fin.prod_univ_four, mul_assoc]
    simp only [At, Matrix.of_apply, hpt, lin]
    exact poly3_eq_coeff _ _ _ _ _ _ k

private lemma cr_mul_den {a1 b1 a2 b2 a3 b3 d1 d2 d3 d4 d5 d6 B s : ℂ}
    (h1 : d1 ≠ 0) (h2 : d2 ≠ 0) (h3 : d3 ≠ 0) (h4 : d4 ≠ 0) (h5 : d5 ≠ 0) (h6 : d6 ≠ 0)
    (hB : B = s * (d1 * d2 * d3 * d4 * d5 * d6)) :
    B * ((a1 * b1 / (d1 * d2)) * (a2 * b2 / (d3 * d4)) * (a3 * b3 / (d5 * d6))) =
      s * ((a1 * b1) * (a2 * b2) * (a3 * b3)) := by
  rw [hB]; field_simp [h1, h2, h3, h4, h5, h6]

private theorem main_proof :
    ∀ u v : Fin 4 → Fin 4 → ℂ, (∀ i j : Fin 4, i ≠ j → dt u v i j j i ≠ 0) →
      D u v + Dt u v =
          (Cr u v 1 0 0 2) * (Cr u v 2 1 1 3) * (Cr u v 0 3 3 2)
          + (Cr u v 1 0 0 2) * (Cr u v 1 2 2 3) * (Cr u v 0 3 3 1)
          + (Cr u v 1 0 0 3) * (Cr u v 2 1 1 3) * (Cr u v 0 2 2 3)
          + (Cr u v 1 0 0 3) * (Cr u v 0 2 2 1) * (Cr u v 1 3 3 2)
          + (Cr u v 2 0 0 3) * (Cr u v 0 1 1 2) * (Cr u v 1 3 3 2)
          + (Cr u v 2 0 0 3) * (Cr u v 0 1 1 3) * (Cr u v 1 2 2 3)
          + (Cr u v 0 1 1 2) * (Cr u v 0 2 2 3) * (Cr u v 0 3 3 1)
          + (Cr u v 0 1 1 3) * (Cr u v 0 2 2 1) * (Cr u v 0 3 3 2)
          - (Cr u v 0 1 2 3) * (Cr u v 1 2 0 3) * (Cr u v 2 0 1 3)
          - (Cr u v 0 1 3 2) * (Cr u v 1 2 3 0) * (Cr u v 2 0 3 1) := by
  intro u v hdt
  have h01 : dt u v 0 1 1 0 ≠ 0 := hdt 0 1 (by decide)
  have h02 : dt u v 0 2 2 0 ≠ 0 := hdt 0 2 (by decide)
  have h03 : dt u v 0 3 3 0 ≠ 0 := hdt 0 3 (by decide)
  have h12 : dt u v 1 2 2 1 ≠ 0 := hdt 1 2 (by decide)
  have h13 : dt u v 1 3 3 1 ≠ 0 := hdt 1 3 (by decide)
  have h23 : dt u v 2 3 3 2 ≠ 0 := hdt 2 3 (by decide)
  have h10 : dt u v 1 0 0 1 = -dt u v 0 1 1 0 := by unfold dt; ring
  have h20 : dt u v 2 0 0 2 = -dt u v 0 2 2 0 := by unfold dt; ring
  have h30 : dt u v 3 0 0 3 = -dt u v 0 3 3 0 := by unfold dt; ring
  have h21 : dt u v 2 1 1 2 = -dt u v 1 2 2 1 := by unfold dt; ring
  have h31 : dt u v 3 1 1 3 = -dt u v 1 3 3 1 := by unfold dt; ring
  have h32 : dt u v 3 2 2 3 = -dt u v 2 3 3 2 := by unfold dt; ring
  have hbeta : beta u v =
      dt u v 0 1 1 0 * dt u v 0 2 2 0 * dt u v 0 3 3 0 *
      dt u v 1 2 2 1 * dt u v 1 3 3 1 * dt u v 2 3 3 2 := by
    unfold beta
    simp only [Fin.prod_univ_four,
      show ¬ ((0 : Fin 4) < 0) by decide, show (0 : Fin 4) < 1 by decide,
      show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
      show ¬ ((1 : Fin 4) < 0) by decide, show ¬ ((1 : Fin 4) < 1) by decide,
      show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide,
      show ¬ ((2 : Fin 4) < 0) by decide, show ¬ ((2 : Fin 4) < 1) by decide,
      show ¬ ((2 : Fin 4) < 2) by decide, show (2 : Fin 4) < 3 by decide,
      show ¬ ((3 : Fin 4) < 0) by decide, show ¬ ((3 : Fin 4) < 1) by decide,
      show ¬ ((3 : Fin 4) < 2) by decide, show ¬ ((3 : Fin 4) < 3) by decide,
      ↓reduceIte, mul_one, one_mul]
    ring
  have hbetat : betat u v = beta u v := by
    unfold betat
    simp only [Fin.prod_univ_four,
      show ¬ ((0 : Fin 4) < 0) by decide, show (0 : Fin 4) < 1 by decide,
      show (0 : Fin 4) < 2 by decide, show (0 : Fin 4) < 3 by decide,
      show ¬ ((1 : Fin 4) < 0) by decide, show ¬ ((1 : Fin 4) < 1) by decide,
      show (1 : Fin 4) < 2 by decide, show (1 : Fin 4) < 3 by decide,
      show ¬ ((2 : Fin 4) < 0) by decide, show ¬ ((2 : Fin 4) < 1) by decide,
      show ¬ ((2 : Fin 4) < 2) by decide, show (2 : Fin 4) < 3 by decide,
      show ¬ ((3 : Fin 4) < 0) by decide, show ¬ ((3 : Fin 4) < 1) by decide,
      show ¬ ((3 : Fin 4) < 2) by decide, show ¬ ((3 : Fin 4) < 3) by decide,
      ↓reduceIte, mul_one, one_mul]
    rw [h10, h20, h30, h21, h31, h32, hbeta]
    ring
  have hbeta_ne : beta u v ≠ 0 := by
    rw [hbeta]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h01 h02) h03) h12) h13) h23
  have hF0 : F_ring (pack u v) = 0 := F_ring_eq_zero_complex (pack u v)
  apply mul_left_cancel₀ hbeta_ne
  have hlhs : beta u v * (D u v + Dt u v) = (A u v).det + (At u v).det := by
    unfold D Dt
    rw [hbetat, mul_add, mul_div_cancel₀ _ hbeta_ne, mul_div_cancel₀ _ hbeta_ne]
  rw [hlhs]
  -- Evaluate beta * each of the 10 RHS products individually via cr_mul_den (zero field_simp)
  have h10ne : dt u v 1 0 0 1 ≠ 0 := hdt 1 0 (by decide)
  have h20ne : dt u v 2 0 0 2 ≠ 0 := hdt 2 0 (by decide)
  have h30ne : dt u v 3 0 0 3 ≠ 0 := hdt 3 0 (by decide)
  have h21ne : dt u v 2 1 1 2 ≠ 0 := hdt 2 1 (by decide)
  have h31ne : dt u v 3 1 1 3 ≠ 0 := hdt 3 1 (by decide)
  have h32ne : dt u v 3 2 2 3 ≠ 0 := hdt 3 2 (by decide)
  have ht1 : beta u v * ((Cr u v 1 0 0 2) * (Cr u v 2 1 1 3) * (Cr u v 0 3 3 2)) =
      -(dt u v 1 0 0 2 * dt u v 0 1 2 0) * -(dt u v 2 1 1 3 * dt u v 1 2 3 1) * -(dt u v 0 3 3 2 * dt u v 3 0 2 3) := by
    have h := cr_mul_den (B := beta u v) (s := -1) h10ne h02 h21ne h13 h03 h32ne
      (a1 := dt u v 1 0 0 2) (b1 := dt u v 0 1 2 0) (a2 := dt u v 2 1 1 3) (b2 := dt u v 1 2 3 1)
      (a3 := dt u v 0 3 3 2) (b3 := dt u v 3 0 2 3) (by rw [hbeta, h10, h21, h32]; ring)
    unfold Cr; rw [h]; ring
  have ht2 : beta u v * ((Cr u v 1 0 0 2) * (Cr u v 1 2 2 3) * (Cr u v 0 3 3 1)) =
      -(dt u v 1 0 0 2 * dt u v 0 1 2 0) * (dt u v 1 2 2 3 * dt u v 2 1 3 2) * -(dt u v 0 3 3 1 * dt u v 3 0 1 3) := by
    have h := cr_mul_den (B := beta u v) (s := 1) h10ne h02 h12 h23 h03 h31ne
      (a1 := dt u v 1 0 0 2) (b1 := dt u v 0 1 2 0) (a2 := dt u v 1 2 2 3) (b2 := dt u v 2 1 3 2)
      (a3 := dt u v 0 3 3 1) (b3 := dt u v 3 0 1 3) (by rw [hbeta, h10, h31]; ring)
    unfold Cr; rw [h]; ring
  have ht3 : beta u v * ((Cr u v 1 0 0 3) * (Cr u v 2 1 1 3) * (Cr u v 0 2 2 3)) =
      -(dt u v 1 0 0 3 * dt u v 0 1 3 0) * -(dt u v 2 1 1 3 * dt u v 1 2 3 1) * (dt u v 0 2 2 3 * dt u v 2 0 3 2) := by
    have h := cr_mul_den (B := beta u v) (s := 1) h10ne h03 h21ne h13 h02 h23
      (a1 := dt u v 1 0 0 3) (b1 := dt u v 0 1 3 0) (a2 := dt u v 2 1 1 3) (b2 := dt u v 1 2 3 1)
      (a3 := dt u v 0 2 2 3) (b3 := dt u v 2 0 3 2) (by rw [hbeta, h10, h21]; ring)
    unfold Cr; rw [h]; ring
  have ht4 : beta u v * ((Cr u v 1 0 0 3) * (Cr u v 0 2 2 1) * (Cr u v 1 3 3 2)) =
      -(dt u v 1 0 0 3 * dt u v 0 1 3 0) * -(dt u v 0 2 2 1 * dt u v 2 0 1 2) * -(dt u v 1 3 3 2 * dt u v 3 1 2 3) := by
    have h := cr_mul_den (B := beta u v) (s := -1) h10ne h03 h02 h21ne h13 h32ne
      (a1 := dt u v 1 0 0 3) (b1 := dt u v 0 1 3 0) (a2 := dt u v 0 2 2 1) (b2 := dt u v 2 0 1 2)
      (a3 := dt u v 1 3 3 2) (b3 := dt u v 3 1 2 3) (by rw [hbeta, h10, h21, h32]; ring)
    unfold Cr; rw [h]; ring
  have ht5 : beta u v * ((Cr u v 2 0 0 3) * (Cr u v 0 1 1 2) * (Cr u v 1 3 3 2)) =
      -(dt u v 2 0 0 3 * dt u v 0 2 3 0) * (dt u v 0 1 1 2 * dt u v 1 0 2 1) * -(dt u v 1 3 3 2 * dt u v 3 1 2 3) := by
    have h := cr_mul_den (B := beta u v) (s := 1) h20ne h03 h01 h12 h13 h32ne
      (a1 := dt u v 2 0 0 3) (b1 := dt u v 0 2 3 0) (a2 := dt u v 0 1 1 2) (b2 := dt u v 1 0 2 1)
      (a3 := dt u v 1 3 3 2) (b3 := dt u v 3 1 2 3) (by rw [hbeta, h20, h32]; ring)
    unfold Cr; rw [h]; ring
  have ht6 : beta u v * ((Cr u v 2 0 0 3) * (Cr u v 0 1 1 3) * (Cr u v 1 2 2 3)) =
      -(dt u v 2 0 0 3 * dt u v 0 2 3 0) * (dt u v 0 1 1 3 * dt u v 1 0 3 1) * (dt u v 1 2 2 3 * dt u v 2 1 3 2) := by
    have h := cr_mul_den (B := beta u v) (s := -1) h20ne h03 h01 h13 h12 h23
      (a1 := dt u v 2 0 0 3) (b1 := dt u v 0 2 3 0) (a2 := dt u v 0 1 1 3) (b2 := dt u v 1 0 3 1)
      (a3 := dt u v 1 2 2 3) (b3 := dt u v 2 1 3 2) (by rw [hbeta, h20]; ring)
    unfold Cr; rw [h]; ring
  have ht7 : beta u v * ((Cr u v 0 1 1 2) * (Cr u v 0 2 2 3) * (Cr u v 0 3 3 1)) =
      (dt u v 0 1 1 2 * dt u v 1 0 2 1) * (dt u v 0 2 2 3 * dt u v 2 0 3 2) * -(dt u v 0 3 3 1 * dt u v 3 0 1 3) := by
    have h := cr_mul_den (B := beta u v) (s := -1) h01 h12 h02 h23 h03 h31ne
      (a1 := dt u v 0 1 1 2) (b1 := dt u v 1 0 2 1) (a2 := dt u v 0 2 2 3) (b2 := dt u v 2 0 3 2)
      (a3 := dt u v 0 3 3 1) (b3 := dt u v 3 0 1 3) (by rw [hbeta, h31]; ring)
    unfold Cr; rw [h]; ring
  have ht8 : beta u v * ((Cr u v 0 1 1 3) * (Cr u v 0 2 2 1) * (Cr u v 0 3 3 2)) =
      (dt u v 0 1 1 3 * dt u v 1 0 3 1) * -(dt u v 0 2 2 1 * dt u v 2 0 1 2) * -(dt u v 0 3 3 2 * dt u v 3 0 2 3) := by
    have h := cr_mul_den (B := beta u v) (s := 1) h01 h13 h02 h21ne h03 h32ne
      (a1 := dt u v 0 1 1 3) (b1 := dt u v 1 0 3 1) (a2 := dt u v 0 2 2 1) (b2 := dt u v 2 0 1 2)
      (a3 := dt u v 0 3 3 2) (b3 := dt u v 3 0 2 3) (by rw [hbeta, h21, h32]; ring)
    unfold Cr; rw [h]; ring
  have ht9 : beta u v * ((Cr u v 0 1 2 3) * (Cr u v 1 2 0 3) * (Cr u v 2 0 1 3)) =
      (dt u v 0 1 2 3 * dt u v 1 0 3 2) * (dt u v 1 2 0 3 * dt u v 2 1 3 0) * -(dt u v 2 0 1 3 * dt u v 0 2 3 1) := by
    have h := cr_mul_den (B := beta u v) (s := -1) h01 h23 h12 h03 h20ne h13
      (a1 := dt u v 0 1 2 3) (b1 := dt u v 1 0 3 2) (a2 := dt u v 1 2 0 3) (b2 := dt u v 2 1 3 0)
      (a3 := dt u v 2 0 1 3) (b3 := dt u v 0 2 3 1) (by rw [hbeta, h20]; ring)
    unfold Cr; rw [h]; ring
  have ht10 : beta u v * ((Cr u v 0 1 3 2) * (Cr u v 1 2 3 0) * (Cr u v 2 0 3 1)) =
      -(dt u v 0 1 3 2 * dt u v 1 0 2 3) * -(dt u v 1 2 3 0 * dt u v 2 1 0 3) * (dt u v 2 0 3 1 * dt u v 0 2 1 3) := by
    have h := cr_mul_den (B := beta u v) (s := 1) h01 h32ne h12 h30ne h20ne h31ne
      (a1 := dt u v 0 1 3 2) (b1 := dt u v 1 0 2 3) (a2 := dt u v 1 2 3 0) (b2 := dt u v 2 1 0 3)
      (a3 := dt u v 2 0 3 1) (b3 := dt u v 0 2 1 3) (by rw [hbeta, h32, h30, h20, h31]; ring)
    unfold Cr; rw [h]; ring
  simp only [mul_add, mul_sub, ht1, ht2, ht3, ht4, ht5, ht6, ht7, ht8, ht9, ht10]
  rw [det_A_eq, det_At_eq]
  have hF_eq :
      det4R
          (poly3 (u 0 1) (v 0 1) (u 0 2) (v 0 2) (u 0 3) (v 0 3))
          (poly3 (u 1 0) (v 1 0) (u 1 2) (v 1 2) (u 1 3) (v 1 3))
          (poly3 (u 2 0) (v 2 0) (u 2 1) (v 2 1) (u 2 3) (v 2 3))
          (poly3 (u 3 0) (v 3 0) (u 3 1) (v 3 1) (u 3 2) (v 3 2)) +
      det4R
          (poly3 (u 1 0) (v 1 0) (u 2 0) (v 2 0) (u 3 0) (v 3 0))
          (poly3 (u 0 1) (v 0 1) (u 2 1) (v 2 1) (u 3 1) (v 3 1))
          (poly3 (u 0 2) (v 0 2) (u 1 2) (v 1 2) (u 3 2) (v 3 2))
          (poly3 (u 0 3) (v 0 3) (u 1 3) (v 1 3) (u 2 3) (v 2 3)) -
        (-(dt u v 1 0 0 2 * dt u v 0 1 2 0) * -(dt u v 2 1 1 3 * dt u v 1 2 3 1) * -(dt u v 0 3 3 2 * dt u v 3 0 2 3)
        + -(dt u v 1 0 0 2 * dt u v 0 1 2 0) * (dt u v 1 2 2 3 * dt u v 2 1 3 2) * -(dt u v 0 3 3 1 * dt u v 3 0 1 3)
        + -(dt u v 1 0 0 3 * dt u v 0 1 3 0) * -(dt u v 2 1 1 3 * dt u v 1 2 3 1) * (dt u v 0 2 2 3 * dt u v 2 0 3 2)
        + -(dt u v 1 0 0 3 * dt u v 0 1 3 0) * -(dt u v 0 2 2 1 * dt u v 2 0 1 2) * -(dt u v 1 3 3 2 * dt u v 3 1 2 3)
        + -(dt u v 2 0 0 3 * dt u v 0 2 3 0) * (dt u v 0 1 1 2 * dt u v 1 0 2 1) * -(dt u v 1 3 3 2 * dt u v 3 1 2 3)
        + -(dt u v 2 0 0 3 * dt u v 0 2 3 0) * (dt u v 0 1 1 3 * dt u v 1 0 3 1) * (dt u v 1 2 2 3 * dt u v 2 1 3 2)
        + (dt u v 0 1 1 2 * dt u v 1 0 2 1) * (dt u v 0 2 2 3 * dt u v 2 0 3 2) * -(dt u v 0 3 3 1 * dt u v 3 0 1 3)
        + (dt u v 0 1 1 3 * dt u v 1 0 3 1) * -(dt u v 0 2 2 1 * dt u v 2 0 1 2) * -(dt u v 0 3 3 2 * dt u v 3 0 2 3)
        + -((dt u v 0 1 2 3 * dt u v 1 0 3 2) * (dt u v 1 2 0 3 * dt u v 2 1 3 0) * -(dt u v 2 0 1 3 * dt u v 0 2 3 1))
        + -((-(dt u v 0 1 3 2 * dt u v 1 0 2 3)) * (-(dt u v 1 2 3 0 * dt u v 2 1 0 3)) * (dt u v 2 0 3 1 * dt u v 0 2 1 3))) =
      F_ring (pack u v) := rfl
  rw [hF0] at hF_eq
  have hsub := sub_eq_zero.mp hF_eq
  rw [hsub]
  simp only [sub_eq_add_neg]

end OMA.S_mo_488028_Proof

theorem OMA.solution : type_of% @OMA.S_mo_488028.main :=
  OMA.S_mo_488028_Proof.main_proof
