import OMAStatements.S_arxiv_2611_03427
import Mathlib

namespace OMA.R_arxiv_2611_03427_R1
open Finset
open scoped Classical

/-- A long subinterval permits a sign after a small shift. -/
def H1 : Prop :=
  ∀ l r u : ℝ, -5 ≤ l → r ≤ 5 → 4.8 ≤ r-l → |u| ≤ 1/2 →
    ∃ t ∈ Set.Icc l r, t-u = -1 ∨ t-u = 1

/-- Causal rounding by successive convex choices. -/
def H2 : Prop :=
  (∀ l r u : ℝ, -5 ≤ l → r ≤ 5 → 4.8 ≤ r-l → |u| ≤ 1/2 →
    ∃ t ∈ Set.Icc l r, t-u = -1 ∨ t-u = 1) →
  ∀ (n : ℕ)
    (S : ℕ → Set (Fin n → ℝ)),
    ((∀ k, Convex ℝ (S k)) ∧ (0 : Fin n → ℝ) ∈ S 0 ∧
    (∀ (i : Fin n) (x : Fin n → ℝ), x ∈ S i.val →
      ∃ y ∈ S (i.val + 1), ∃ z ∈ S (i.val + 1),
        (∀ j, j ≠ i → y j = x j ∧ z j = x j) ∧
        -5 ≤ y i ∧ z i ≤ 5 ∧ 4.8 ≤ z i - y i)) →
  ∀ (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
    (∀ (i : Fin n) x y, (∀ j, j < i → x j = y j) → T x i = T y i) →
    (∀ x ∈ S n, ∀ i, |T x i| ≤ 1/2) →
    ∃ x ∈ S n, ∀ i, (x - T x) i = -1 ∨ (x - T x) i = 1

/-- Aggregate conditional choices from a finite mixture of translated trees. -/
def H3 : Prop :=
  ∀ (n : ℕ)
    (m : ℕ) (p : Fin m → ℝ) (b : Fin m → Fin n → ℝ)
    (A : Fin m → ℕ → Set (Fin n → ℝ)),
    ((∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧
    (∀ a k, Convex ℝ (A a k)) ∧
    (∃ c : Fin m → Fin n → ℝ, (∀ a, c a ∈ A a 0) ∧ ∑ a, p a • c a = 0) ∧
    (∀ i, 4.8 ≤ ∑ a, p a * b a i) ∧
    (∀ (a : Fin m) (i : Fin n) x, x ∈ A a i.val →
      ∃ y ∈ A a (i.val + 1), ∃ z ∈ A a (i.val + 1),
        (∀ j, j ≠ i → y j = x j ∧ z j = x j) ∧
        x i - 5 ≤ y i ∧ z i ≤ x i + 5 ∧ b a i ≤ z i - y i)) →
  ∃ (S : ℕ → Set (Fin n → ℝ)),
    (∀ k, Convex ℝ (S k)) ∧ (0 : Fin n → ℝ) ∈ S 0 ∧
    (∀ (i : Fin n) (x : Fin n → ℝ), x ∈ S i.val →
      ∃ y ∈ S (i.val + 1), ∃ z ∈ S (i.val + 1),
        (∀ j, j ≠ i → y j = x j ∧ z j = x j) ∧
        -5 ≤ y i ∧ z i ≤ 5 ∧ 4.8 ≤ z i - y i) ∧
    ∀ x ∈ S n, ∃ f : Fin m → Fin n → ℝ,
      (∀ a, f a ∈ A a n) ∧ ∑ a, p a • f a = x

/-- Existence of a bounded mixture after ordering and triangular feedback. -/
def H4 : Prop :=
  ∃ C : ℝ, 0 < C ∧
  ∀ (d n : ℕ) (v : Fin n → EuclideanSpace ℝ (Fin d)),
    (∀ i, ‖v i‖ ≤ 1) →
    ∃ (order : Equiv.Perm (Fin n)) (T : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℝ)),
    (∀ (i : Fin n) x y, (∀ j, j < i → x j = y j) → T x i = T y i) ∧
    ∃ (m : ℕ) (p : Fin m → ℝ) (b : Fin m → Fin n → ℝ)
    (A : Fin m → ℕ → Set (Fin n → ℝ)),
    (∀ a, 0 ≤ p a) ∧ (∑ a, p a) = 1 ∧
    (∀ a k, Convex ℝ (A a k)) ∧
    (∃ c : Fin m → Fin n → ℝ, (∀ a, c a ∈ A a 0) ∧ ∑ a, p a • c a = 0) ∧
    (∀ i, 4.8 ≤ ∑ a, p a * b a i) ∧
    (∀ (a : Fin m) (i : Fin n) x, x ∈ A a i.val →
      ∃ y ∈ A a (i.val + 1), ∃ z ∈ A a (i.val + 1),
        (∀ j, j ≠ i → y j = x j ∧ z j = x j) ∧
        x i - 5 ≤ y i ∧ z i ≤ x i + 5 ∧ b a i ≤ z i - y i) ∧
    ∀ a, ∀ x ∈ A a n, (∀ i, |T x i| ≤ 1/2) ∧
      ∀ k ≤ n, ∀ j : Fin d,
        |∑ i ∈ univ.filter (fun i : Fin n => i.val < k),
          (x - T x) i * v (order i) j| ≤ C

theorem main : H1 → H2 → H3 → H4 → type_of% @OMA.S_arxiv_2611_03427.main := by
  intro scalar round aggregate cert
  obtain ⟨C,hC,cert⟩ := cert
  refine ⟨C,hC,?_⟩
  intro d n v hv
  obtain ⟨order,T,hT,m,p,b,A,hp,hp1,ha,hc,hb,hs,hend⟩ := cert d n v hv
  obtain ⟨S,hS,h0,hstep,hfin⟩ := aggregate n m p b A ⟨hp,hp1,ha,hc,hb,hs⟩
  have bound (x) (hx : x ∈ S n) : ∀ i, |T x i| ≤ 1/2 := by
    obtain ⟨f,hf,rfl⟩ := hfin x hx
    intro i
    rw [map_sum, Finset.sum_apply]
    apply (abs_sum_le_sum_abs _ _).trans
    calc
      _ ≤ ∑ a, p a * (1/2) := by
        apply sum_le_sum
        intro a _
        simp only [map_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_nonneg (hp a)]
        exact mul_le_mul_of_nonneg_left ((hend a _ (hf a)).1 i) (hp a)
      _ = _ := by rw [← sum_mul,hp1,one_mul]
  obtain ⟨x,hx,hsign⟩ := round scalar n S ⟨hS,h0,hstep⟩ T hT bound
  refine ⟨order,x - T x,hsign,?_⟩
  intro k hk j
  obtain ⟨f,hf,rfl⟩ := hfin x hx
  rw [map_sum, ← sum_sub_distrib]
  simp only [Finset.sum_apply, map_smul, ← smul_sub, Pi.smul_apply, smul_eq_mul, sum_mul]
  rw [sum_comm]
  apply (abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ a, p a * C := by
      apply sum_le_sum
      intro a _
      simp only [mul_assoc, ← mul_sum, abs_mul, abs_of_nonneg (hp a)]
      exact mul_le_mul_of_nonneg_left ((hend a _ (hf a)).2 k hk j) (hp a)
    _ = _ := by rw [← sum_mul,hp1,one_mul]

end OMA.R_arxiv_2611_03427_R1
