import OMAStatements.S_mo_495545
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

open scoped BigOperators

namespace N0

def Q5 (A : ℕ → ℕ → ℤ) : Prop :=
  ∀ n k, n < k → A n k = 0

private def idMat (n k : ℕ) : ℤ :=
  if n = k then 1 else 0

def Q0 (A B : ℕ → ℕ → ℤ) (n k : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), A n i * B i k

def Q3 (A : ℕ → ℕ → ℤ) (n k : ℕ) : ℤ :=
  A (n + 1) (k + 1)

def Q2 (A : ℕ → ℕ → ℤ) (n k : ℕ) : ℤ :=
  (-1 : ℤ) ^ (n + k) * A n k

def Q4 (A : ℕ → ℕ → ℤ) (v : ℕ → ℤ) (n : ℕ) : ℤ :=
  ∑ i ∈ Finset.range (n + 1), A n i * v i

def Q9 (v : ℕ → ℤ) (n : ℕ) : ℤ :=
  v (n + 1)

private def e0 (n : ℕ) : ℤ :=
  if n = 0 then 1 else 0

def Q1 (A : ℕ → ℕ → ℤ) : ℕ → ℕ → ℕ → ℤ
  | 0 => idMat
  | p + 1 => Q0 (Q1 A p) A

lemma Q33 : Q5 idMat := by
  intro n k hnk
  simp [idMat, hnk.ne]

lemma Q14 {A B : ℕ → ℕ → ℤ} (hB : Q5 B) :
    Q5 (Q0 A B) := by
  intro n k hnk
  apply Finset.sum_eq_zero
  intro i hi
  rw [Finset.mem_range] at hi
  rw [hB i k (by omega), mul_zero]

lemma Q15 {A : ℕ → ℕ → ℤ} (hA : Q5 A) :
    Q5 (Q2 A) := by
  intro n k hnk
  simp [Q2, hA n k hnk]

lemma Q7 {A : ℕ → ℕ → ℤ} (hA : Q5 A) (p : ℕ) :
    Q5 (Q1 A p) := by
  induction p with
  | zero => exact Q33
  | succ p _ => exact Q14 hA

lemma Q12 (A : ℕ → ℕ → ℤ) :
    Q0 idMat A = A := by
  funext n k
  unfold Q0 idMat
  rw [Finset.sum_eq_single n]
  · simp
  · intro i _ hin
    simp [hin.symm]
  · intro hn
    exfalso
    exact hn (Finset.mem_range.mpr (Nat.lt_succ_self n))

lemma Q13 {A : ℕ → ℕ → ℤ} (hA : Q5 A) :
    Q0 A idMat = A := by
  funext n k
  unfold Q0 idMat
  by_cases hk : k ≤ n
  · rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [hik]
    · intro hkn
      exfalso
      exact hkn (Finset.mem_range.mpr (by omega))
  · rw [hA n k (by omega)]
    apply Finset.sum_eq_zero
    intro i hi
    rw [Finset.mem_range] at hi
    have hik : i ≠ k := by omega
    simp [hik]

lemma Q8 (A : ℕ → ℕ → ℤ) {B : ℕ → ℕ → ℤ} (hB : Q5 B)
    (C : ℕ → ℕ → ℤ) :
    Q0 (Q0 A B) C = Q0 A (Q0 B C) := by
  funext n k
  unfold Q0
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hcomm : ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), A n i * B i j * C j k =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), A n i * B i j * C j k :=
    Finset.sum_comm
  rw [hcomm]
  simp_rw [mul_assoc]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp hi)))
    fun j hj hjn => ?_
  rw [Finset.mem_range] at hj hjn
  rw [hB i j (by omega), zero_mul, mul_zero]

lemma Q18 (A : ℕ → ℕ → ℤ) {B : ℕ → ℕ → ℤ} (hB : Q5 B) :
    Q3 (Q0 A B) = Q0 (Q3 A) (Q3 B) := by
  funext n k
  unfold Q3 Q0
  rw [Finset.sum_range_succ']
  rw [hB 0 (k + 1) (Nat.zero_lt_succ k), mul_zero, add_zero]

lemma Q20 (n i k : ℕ) :
    (-1 : ℤ) ^ (n + i) * (-1 : ℤ) ^ (i + k) = (-1 : ℤ) ^ (n + k) := by
  rw [← pow_add, show n + i + (i + k) = (n + k) + 2 * i by omega, pow_add, pow_mul,
    show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, mul_one]

lemma Q19 (A B : ℕ → ℕ → ℤ) :
    Q2 (Q0 A B) = Q0 (Q2 A) (Q2 B) := by
  funext n k
  unfold Q2 Q0
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  calc
    (-1 : ℤ) ^ (n + k) * (A n i * B i k)
        = ((-1 : ℤ) ^ (n + i) * (-1 : ℤ) ^ (i + k)) * (A n i * B i k) := by
          rw [Q20]
    _ = (-1 : ℤ) ^ (n + i) * A n i * ((-1 : ℤ) ^ (i + k) * B i k) := by ring

lemma Q28 : Q2 idMat = idMat := by
  funext n k
  unfold Q2 idMat
  split_ifs with h
  · subst h
    rw [show n + n = 2 * n by omega, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, mul_one]
  · ring

lemma Q22 (A : ℕ → ℕ → ℤ) :
    Q3 (Q2 A) = Q2 (Q3 A) := by
  funext n k
  unfold Q3 Q2
  rw [show n + 1 + (k + 1) = (n + k) + 2 by omega, pow_add, show (-1 : ℤ) ^ 2 = 1 by decide,
    mul_one]

lemma Q23 (A : ℕ → ℕ → ℤ) :
    Q2 (Q2 A) = A := by
  funext n k
  unfold Q2
  rw [← mul_assoc, ← pow_add, show n + k + (n + k) = 2 * (n + k) by omega, pow_mul,
    show (-1 : ℤ) ^ 2 = 1 by decide, one_pow, one_mul]

lemma Q10 {A : ℕ → ℕ → ℤ} (hA : Q5 A) (p : ℕ) :
    Q1 A (p + 1) = Q0 A (Q1 A p) := by
  induction p with
  | zero =>
    simp [Q1, Q12, Q13 hA]
  | succ p ih =>
    calc
      Q1 A (p + 2) = Q0 (Q1 A (p + 1)) A := rfl
      _ = Q0 (Q0 A (Q1 A p)) A := by rw [ih]
      _ = Q0 A (Q0 (Q1 A p) A) := Q8 A (Q7 hA p) A
      _ = Q0 A (Q1 A (p + 1)) := rfl

lemma Q35 {A : ℕ → ℕ → ℤ} (hA : Q5 A) (a b : ℕ) :
    Q1 A (a + b) = Q0 (Q1 A a) (Q1 A b) := by
  induction b with
  | zero =>
    simp [Q1, Q13 (Q7 hA a)]
  | succ b ih =>
    rw [← add_assoc, show Q1 A (a + b + 1) = Q0 (Q1 A (a + b)) A from rfl]
    rw [ih, Q8 (Q1 A a) (Q7 hA b) A]
    rfl

lemma Q29 {A : ℕ → ℕ → ℤ} (hA : Q5 A) (p : ℕ) :
    Q1 (Q0 A A) p = Q1 A (2 * p) := by
  induction p with
  | zero => rfl
  | succ p ih =>
    change Q0 (Q1 (Q0 A A) p) (Q0 A A) = Q1 A (2 * p + 2)
    rw [ih, ← Q8 (Q1 A (2 * p)) hA A]
    rfl

lemma Q30 : Q3 idMat = idMat := by
  funext n k
  unfold Q3 idMat
  simp

lemma Q26 {A : ℕ → ℕ → ℤ} (hA : Q5 A) (p : ℕ) :
    Q3 (Q1 A p) = Q1 (Q3 A) p := by
  induction p with
  | zero => exact Q30
  | succ p ih =>
    change Q3 (Q0 (Q1 A p) A) = Q0 (Q1 (Q3 A) p) (Q3 A)
    rw [Q18 (Q1 A p) hA, ih]

lemma Q11 (T : ℕ → ℕ → ℤ)
    (hlt : Q5 T) (hrec : Q3 T = Q0 T T) (d n k : ℕ) :
    T (n + d) (k + d) = Q1 T (2 ^ d) n k := by
  induction d generalizing n k with
  | zero =>
    simp [Q1, Q12]
  | succ d ih =>
    have h1 : T (n + (d + 1)) (k + (d + 1)) = Q3 (fun a b => T (a + d) (b + d)) n k := by
      unfold Q3
      ring_nf
    have h2 : (fun a b => T (a + d) (b + d)) = Q1 T (2 ^ d) := by
      funext a b
      exact ih a b
    rw [h1, h2, Q26 hlt (2 ^ d), hrec, Q29 hlt (2 ^ d),
      show 2 * 2 ^ d = 2 ^ (d + 1) by ring]

lemma Q31 (T : ℕ → ℕ → ℤ)
    (h0 : ∀ n, T n 0 = 1) (hlt : Q5 T) (hrec : Q3 T = Q0 T T) :
    ∀ n k, Q0 T (Q2 T) n k = idMat n k := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro k
    cases n with
    | zero =>
      unfold Q0 Q2 idMat
      rw [Finset.sum_range_one]
      cases k with
      | zero => simp [h0 0]
      | succ k => simp [hlt 0 (k + 1) (Nat.zero_lt_succ k)]
    | succ n =>
      cases k with
      | zero =>
        unfold Q0 Q2 idMat
        simp only [add_zero]
        rw [Finset.sum_range_succ']
        simp only [pow_zero, h0 0, mul_one]
        have hstep : ∑ j ∈ Finset.range (n + 1), T (n + 1) (j + 1) * ((-1 : ℤ) ^ (j + 1) * T (j + 1) 0) =
            - ∑ r ∈ Finset.range (n + 1), T n r * ∑ j ∈ Finset.range (n + 1), T r j * (-1 : ℤ) ^ j := by
          have hsub : ∀ j ∈ Finset.range (n + 1),
              T (n + 1) (j + 1) * ((-1 : ℤ) ^ (j + 1) * T (j + 1) 0) =
              - (∑ r ∈ Finset.range (n + 1), T n r * (T r j * (-1 : ℤ) ^ j)) := by
            intro j _
            have hT : T (n + 1) (j + 1) = ∑ r ∈ Finset.range (n + 1), T n r * T r j := by
              have := congrFun (congrFun hrec n) j
              simpa [Q3, Q0] using this
            rw [h0 (j + 1), mul_one, hT, pow_succ, Finset.sum_mul, ← Finset.sum_neg_distrib]
            refine Finset.sum_congr rfl fun r _ => ?_
            ring
          rw [Finset.sum_congr rfl hsub, Finset.sum_neg_distrib, Finset.sum_comm]
          congr 1
          refine Finset.sum_congr rfl fun r _ => ?_
          rw [← Finset.mul_sum]
        rw [hstep, h0 (n + 1)]
        have hinner : ∑ r ∈ Finset.range (n + 1), T n r * ∑ j ∈ Finset.range (n + 1), T r j * (-1 : ℤ) ^ j = 1 := by
          have hterm : ∀ r ∈ Finset.range (n + 1),
              T n r * ∑ j ∈ Finset.range (n + 1), T r j * (-1 : ℤ) ^ j = T n r * idMat r 0 := by
            intro r hr
            rw [Finset.mem_range] at hr
            congr 1
            have hsum : ∑ j ∈ Finset.range (n + 1), T r j * (-1 : ℤ) ^ j =
                ∑ j ∈ Finset.range (r + 1), T r j * (-1 : ℤ) ^ j := by
              symm
              refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp hr)))
                fun j hj hjn => ?_
              rw [Finset.mem_range] at hj hjn
              rw [hlt r j (by omega), zero_mul]
            rw [hsum]
            have hih := ih r hr 0
            simpa [Q0, Q2, h0] using hih
          rw [Finset.sum_congr rfl hterm]
          have hmid := congrFun (congrFun (Q13 hlt) n) 0
          simpa [Q0, h0 n] using hmid
        rw [hinner]
        simp
      | succ k =>
        have h1 : Q0 T (Q2 T) (n + 1) (k + 1) =
            Q3 (Q0 T (Q2 T)) n k := rfl
        rw [h1, Q18 T (Q15 hlt), hrec, Q22, hrec,
          Q19]
        have hassoc1 := congrFun (congrFun (Q8 (Q0 T T) (Q15 hlt) (Q2 T)) n) k
        change Q0 (Q0 T T) (Q0 (Q2 T) (Q2 T)) n k = idMat (n + 1) (k + 1)
        rw [← hassoc1]
        have hmid : Q0 (Q0 T T) (Q2 T) = Q0 T (Q0 T (Q2 T)) :=
          Q8 T hlt (Q2 T)
        rw [hmid]
        have hcollapse : ∀ j ∈ Finset.range (n + 1),
            Q0 T (Q0 T (Q2 T)) n j = T n j := by
          intro j _
          unfold Q0
          have hsub : ∀ i ∈ Finset.range (n + 1),
              T n i * (∑ r ∈ Finset.range (i + 1), T i r * Q2 T r j) =
              T n i * idMat i j := by
            intro i hi
            rw [Finset.mem_range] at hi
            congr 1
            exact ih i hi j
          rw [Finset.sum_congr rfl hsub]
          have hid := congrFun (congrFun (Q13 hlt) n) j
          simpa [Q0] using hid
        have houter : Q0 (Q0 T (Q0 T (Q2 T))) (Q2 T) n k =
            Q0 T (Q2 T) n k := by
          unfold Q0
          refine Finset.sum_congr rfl fun j hj => ?_
          change Q0 T (Q0 T (Q2 T)) n j * Q2 T j k = T n j * Q2 T j k
          rw [hcollapse j hj]
        rw [houter, ih n (Nat.lt_succ_self n) k]
        simp [idMat]

lemma Q32 (T : ℕ → ℕ → ℤ)
    (h0 : ∀ n, T n 0 = 1) (hlt : Q5 T) (hrec : Q3 T = Q0 T T) :
    Q0 (Q2 T) T = idMat := by
  have h1 : Q0 T (Q2 T) = idMat := by
    funext n k
    exact Q31 T h0 hlt hrec n k
  have h2 := congrArg Q2 h1
  rw [Q19, Q23, Q28] at h2
  exact h2

lemma Q6 (A : ℕ → ℕ → ℤ) {B : ℕ → ℕ → ℤ} (hB : Q5 B)
    (v : ℕ → ℤ) :
    Q4 (Q0 A B) v = Q4 A (Q4 B v) := by
  funext n
  unfold Q4 Q0
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  have hcomm : ∑ j ∈ Finset.range (n + 1), ∑ i ∈ Finset.range (n + 1), A n i * B i j * v j =
      ∑ i ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), A n i * B i j * v j :=
    Finset.sum_comm
  rw [hcomm]
  simp_rw [mul_assoc]
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [Finset.mem_range] at hi
  symm
  refine Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ (Nat.lt_succ_iff.mp hi)))
    fun j hj hjn => ?_
  rw [Finset.mem_range] at hj hjn
  rw [hB i j (by omega), zero_mul, mul_zero]

lemma Q34 (v : ℕ → ℤ) : Q4 idMat v = v := by
  funext n
  unfold Q4 idMat
  rw [Finset.sum_eq_single n]
  · simp
  · intro i _ hin
    simp [hin.symm]
  · intro hn
    exfalso
    exact hn (Finset.mem_range.mpr (Nat.lt_succ_self n))

lemma Q16 (A : ℕ → ℕ → ℤ) (n : ℕ) :
    Q4 A e0 n = A n 0 := by
  unfold Q4 e0
  rw [Finset.sum_eq_single 0]
  · simp
  · intro i _ hi0
    simp [hi0]
  · intro h0
    exfalso
    exact h0 (Finset.mem_range.mpr (Nat.zero_lt_succ n))

lemma Q21 (A : ℕ → ℕ → ℤ) (s : Finset ℕ) (f : ℕ → ℕ → ℤ) (n : ℕ) :
    Q4 A (fun i => ∑ j ∈ s, f j i) n = ∑ j ∈ s, Q4 A (f j) n := by
  unfold Q4
  simp_rw [Finset.mul_sum]
  exact Finset.sum_comm

lemma Q36 (T : ℕ → ℕ → ℤ) (h0 : ∀ n, T n 0 = 1) (p : ℕ) :
    Q1 T p 0 0 = 1 := by
  induction p with
  | zero => simp [Q1, idMat]
  | succ p ih =>
    change Q0 (Q1 T p) T 0 0 = 1
    simp [Q0, ih, h0 0]

lemma Q27 (T : ℕ → ℕ → ℤ)
    (h0 : ∀ n, T n 0 = 1) (hlt : Q5 T) (hrec : Q3 T = Q0 T T)
    (p m : ℕ) :
    Q9 (fun n => Q1 T (p + 1) n 0) m =
      1 + Q4 (Q0 T T) (Q9 (fun n => Q1 T p n 0)) m := by
  have hleft : Q1 T (p + 1) (m + 1) 0 =
      Q4 T (fun n => Q1 T p n 0) (m + 1) := by
    rw [Q10 hlt p, ← Q16 (Q0 T (Q1 T p)) (m + 1),
      Q6 T (Q7 hlt p) e0]
    congr 1
    funext i
    exact Q16 (Q1 T p) i
  change Q1 T (p + 1) (m + 1) 0 = _
  rw [hleft]
  unfold Q4
  rw [Finset.sum_range_succ']
  dsimp only
  rw [Q36 T h0 p, h0 (m + 1), mul_one, add_comm]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  have hT : T (m + 1) (j + 1) = Q0 T T m j := by
    have := congrFun (congrFun hrec m) j
    simpa [Q3] using this
  rw [hT]
  rfl

lemma Q24 (T : ℕ → ℕ → ℤ)
    (h0 : ∀ n, T n 0 = 1) (hlt : Q5 T) (hrec : Q3 T = Q0 T T)
    (p m : ℕ) :
    Q9 (fun n => Q1 T p n 0) m =
      ∑ j ∈ Finset.range p, Q4 (Q1 T (2 * j)) (fun _ => (1 : ℤ)) m := by
  induction p generalizing m with
  | zero =>
    simp [Q9, Q1, idMat]
  | succ p ih =>
    rw [Q27 T h0 hlt hrec p m]
    have ih_fun : Q9 (fun n => Q1 T p n 0) =
        fun i => ∑ j ∈ Finset.range p, Q4 (Q1 T (2 * j)) (fun _ => (1 : ℤ)) i := by
      funext i
      exact ih i
    rw [ih_fun, Finset.sum_range_succ', add_comm (1 : ℤ)]
    congr 1
    · rw [Q21]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [← Q6 (Q0 T T) (Q7 hlt (2 * j))]
      have hmul : Q0 (Q0 T T) (Q1 T (2 * j)) = Q1 T (2 * (j + 1)) := by
        calc
          Q0 (Q0 T T) (Q1 T (2 * j))
              = Q0 (Q1 T 2) (Q1 T (2 * j)) := by
                congr 1
                simp [Q1, Q12]
          _ = Q1 T (2 + 2 * j) := (Q35 hlt 2 (2 * j)).symm
          _ = Q1 T (2 * (j + 1)) := by ring_nf
      rw [hmul]
    · simp [Q1, Q34]

lemma Q25 (f : ℕ → ℤ) (p : ℕ) :
    ∑ j ∈ Finset.range p, (f (j + 1) - f j) = f p - f 0 := by
  induction p with
  | zero => simp
  | succ p ih =>
    rw [Finset.sum_range_succ, ih]
    ring

lemma Q17 (T : ℕ → ℕ → ℤ)
    (h0 : ∀ n, T n 0 = 1) (hlt : Q5 T) (hrec : Q3 T = Q0 T T)
    (p m : ℕ) (hm : 0 < m) :
    Q4 T (Q9 (fun n => Q1 T p n 0)) m -
      Q4 (Q2 T) (Q9 (fun n => Q1 T p n 0)) m =
      Q1 T (2 * p) m 0 := by
  have hsu : Q9 (fun n => Q1 T p n 0) =
      fun i => ∑ j ∈ Finset.range p, Q4 (Q1 T (2 * j)) (fun _ => (1 : ℤ)) i := by
    funext i
    exact Q24 T h0 hlt hrec p i
  have hones : (fun _ : ℕ => (1 : ℤ)) = Q4 T e0 := by
    funext i
    rw [Q16, h0 i]
  rw [hsu, Q21, Q21, hones]
  have hpos : ∀ j ∈ Finset.range p,
      Q4 T (Q4 (Q1 T (2 * j)) (Q4 T e0)) m = Q1 T (2 * (j + 1)) m 0 := by
    intro j _
    rw [← Q6 (Q1 T (2 * j)) hlt e0,
      ← Q6 T (Q14 hlt) e0]
    have hpow : Q0 T (Q0 (Q1 T (2 * j)) T) = Q1 T (2 * (j + 1)) := by
      change Q0 T (Q1 T (2 * j + 1)) = Q1 T (2 * (j + 1))
      rw [← Q10 hlt (2 * j + 1), show 2 * j + 1 + 1 = 2 * (j + 1) by omega]
    rw [hpow, Q16]
  have hneg : ∀ j ∈ Finset.range p,
      Q4 (Q2 T) (Q4 (Q1 T (2 * j)) (Q4 T e0)) m = Q1 T (2 * j) m 0 := by
    intro j _
    rw [← Q6 (Q1 T (2 * j)) hlt e0,
      ← Q6 (Q2 T) (Q14 hlt) e0]
    have hcomm : Q0 (Q1 T (2 * j)) T = Q0 T (Q1 T (2 * j)) := by
      change Q1 T (2 * j + 1) = Q0 T (Q1 T (2 * j))
      exact Q10 hlt (2 * j)
    rw [hcomm, ← Q8 (Q2 T) hlt (Q1 T (2 * j)),
      Q32 T h0 hlt hrec, Q12, Q16]
  rw [Finset.sum_congr rfl hpos, Finset.sum_congr rfl hneg, ← Finset.sum_sub_distrib]
  rw [Q25 (fun j => Q1 T (2 * j) m 0) p]
  simp [Q1, idMat, hm.ne']

end N0

theorem OMA.solution : type_of% @OMA.S_mo_495545.main := by
  intro T h0 hlt hrec n k hk0 hkn
  let m : ℕ := n - k
  have hm_pos : 0 < m := by omega
  have hnk : n = m + k := by omega
  let p : ℕ := 2 ^ (k - 1)
  have h2p : 2 * p = 2 ^ k := by
    dsimp [p]
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk_eq]
    ring
  have h_lhs : T n k = N0.Q1 T (2 * p) m 0 := by
    rw [h2p, ← N0.Q11 T hlt (by funext a b; exact hrec a b) k m 0]
    simp [hnk]
  have h_diff := N0.Q17 T h0 hlt
    (by funext a b; exact hrec a b) p m hm_pos
  rw [← h_diff] at h_lhs
  rw [h_lhs]
  unfold N0.Q4 N0.Q2 N0.Q9
  rw [← Finset.sum_sub_distrib, Finset.sum_range_succ]
  dsimp only
  have hlast : T m m * N0.Q1 T p (m + 1) 0 -
      (-1 : ℤ) ^ (m + m) * T m m * N0.Q1 T p (m + 1) 0 = 0 := by
    rw [show m + m = 2 * m by omega, pow_mul, show (-1 : ℤ) ^ 2 = 1 by decide, one_pow]
    ring
  rw [hlast, add_zero]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hu : N0.Q1 T p (i + 1) 0 = T (k + i) (k - 1) := by
    have hs := N0.Q11 T hlt (by funext a b; exact hrec a b)
      (k - 1) (i + 1) 0
    rw [← hs]
    have harg1 : i + 1 + (k - 1) = k + i := by omega
    have harg2 : 0 + (k - 1) = k - 1 := by omega
    rw [harg1, harg2]
  rw [hu]
  have hsign : (-1 : ℤ) ^ (n + k + i + 1) = - ((-1 : ℤ) ^ (m + i)) := by
    rw [show n + k + i + 1 = (m + i) + 2 * k + 1 by omega, pow_add, pow_add, pow_mul,
      show (-1 : ℤ) ^ 2 = 1 by decide, one_pow]
    ring
  rw [hsign]
  change T (n - k) i * T (k + i) (k - 1) -
      (-1 : ℤ) ^ (m + i) * T (n - k) i * T (k + i) (k - 1) =
    T (n - k) i * T (k + i) (k - 1) * (1 + -((-1 : ℤ) ^ (m + i)))
  ring
