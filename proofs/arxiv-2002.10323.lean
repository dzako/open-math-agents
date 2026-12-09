import OMAStatements.S_arxiv_2002_10323
import Mathlib

-- Lemma 2.13, Lemma 2.17 and Corollary 2.18 of arXiv:2002.10323. The product bound is an induction
-- on the list; the alternating commutator bound uses three defect inequalities; the general bound
-- passes to the alternating map g ↦ (φ g - φ g⁻¹) / 2, which has defect at most D and is within D
-- of φ.

namespace OMA.Proof_arxiv_2002_10323

theorem list_bound {G : Type*} [Group G] (φ : G → ℝ) (D : ℝ)
    (hD : ∀ g h : G, |φ g + φ h - φ (g * h)| ≤ D) :
    ∀ l : List G, l ≠ [] → |(l.map φ).sum - φ l.prod| ≤ ((l.length : ℝ) - 1) * D := by
  intro l
  induction l with
  | nil => intro h; exact absurd rfl h
  | cons a t ih =>
    intro _
    rcases t with _ | ⟨b, t⟩
    · simp
    · have h1 := ih (by simp)
      have h2 := hD a (b :: t).prod
      simp only [List.map_cons, List.sum_cons, List.prod_cons, List.length_cons,
        Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
      rw [abs_le] at h1 h2 ⊢
      constructor <;> nlinarith [h1.1, h1.2, h2.1, h2.2]

theorem alt_bound {G : Type*} [Group G] (φ : G → ℝ) (D : ℝ)
    (hD : ∀ g h : G, |φ g + φ h - φ (g * h)| ≤ D) (halt : ∀ g : G, φ g⁻¹ = -φ g) (g h : G) :
    |φ (g * h * g⁻¹ * h⁻¹)| ≤ 3 * D := by
  have h1 := hD g h
  have h2 := hD g⁻¹ h⁻¹
  have h3 := hD (g * h) (g⁻¹ * h⁻¹)
  have e : g * h * (g⁻¹ * h⁻¹) = g * h * g⁻¹ * h⁻¹ := by simp [mul_assoc]
  rw [e] at h3
  rw [halt g, halt h] at h2
  rw [abs_le] at h1 h2 h3 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2, h3.1, h3.2]

end OMA.Proof_arxiv_2002_10323

open OMA.Proof_arxiv_2002_10323 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2002_10323.main := by
  intro G _ φ hφ
  have hD : ∀ g h : G, |φ g + φ h - φ (g * h)| ≤ OMA.S_arxiv_2002_10323.defect φ :=
    fun g h => le_ciSup hφ (g, h)
  refine ⟨list_bound φ _ hD, fun halt => alt_bound φ _ hD halt, fun g h => ?_⟩
  set D := OMA.S_arxiv_2002_10323.defect φ
  have h1 : |φ (1 : G)| ≤ D := by
    have := hD 1 1
    simpa using this
  have hclose : ∀ x : G, |φ x - (φ x - φ x⁻¹) / 2| ≤ D := by
    intro x
    have h2 := hD x x⁻¹
    rw [mul_inv_cancel] at h2
    rw [abs_le] at h1 h2 ⊢
    constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
  have hD' : ∀ a b : G, |(φ a - φ a⁻¹) / 2 + (φ b - φ b⁻¹) / 2
      - (φ (a * b) - φ (a * b)⁻¹) / 2| ≤ D := by
    intro a b
    have h2 := hD a b
    have h3 := hD b⁻¹ a⁻¹
    rw [← mul_inv_rev] at h3
    rw [abs_le] at h2 h3 ⊢
    constructor <;> linarith [h2.1, h2.2, h3.1, h3.2]
  have h3 := alt_bound (fun x => (φ x - φ x⁻¹) / 2) D hD' (fun x => by simp; ring) g h
  have h4 := hclose (g * h * g⁻¹ * h⁻¹)
  rw [abs_le] at h3 h4 ⊢
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]
