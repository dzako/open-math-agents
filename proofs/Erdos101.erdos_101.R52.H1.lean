import OMAReductions.R_Erdos101_erdos_101_R52
import Mathlib

-- Step Erdos101.erdos_101.R52.H1: isotomic conjugacy (Neuberg-Tarry) and the parallelism dichotomy.
-- Credit: @faddat

/-!
With `U = [Q - A, C - A]`, `V = [B - A, Q - A]` and the signed areas `w_A, w_B, w_C` of `P` (sum `Δ`), the
cevians through `P` give `r₁ (w_B + w_C) = w_C`, `r₂ (w_A + w_C) = w_A`, `r₃ (w_A + w_B) = w_B`, and the
isotomic cevians are the lines `w_C V = w_B U`, `w_A U + (w_A + w_C) V = w_A Δ`,
`(w_A + w_B) U + w_A V = w_A Δ`. Two of them meet exactly where `E U = w_C w_A Δ`, `E V = w_A w_B Δ`,
which is impossible when `E = 0` and lies on the third when `E ≠ 0`.
-/

namespace OMA.R52H1Proof

open EuclideanGeometry

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma pt_eq {X Y : EuclideanSpace ℝ (Fin 2)} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma mkpt (x y : ℝ) : ∃ R : EuclideanSpace ℝ (Fin 2), R 0 = x ∧ R 1 = y :=
  ⟨!₂[x, y], by simp, by simp⟩

lemma axis {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {U V : EuclideanSpace ℝ (Fin 2)} (hUV : U ≠ V) (hU : U ∈ L) (hV : V ∈ L) {n0 n1 c : ℝ}
    (hn : n0 ≠ 0 ∨ n1 ≠ 0) (eU : n0 * U 0 + n1 * U 1 = c) (eV : n0 * V 0 + n1 * V 1 = c)
    (X : EuclideanSpace ℝ (Fin 2)) : X ∈ L ↔ n0 * X 0 + n1 * X 1 = c := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hU hV hUV, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [lm, lm]
    linear_combination (1 - t) * eU + t * eV
  · intro eX
    have cross : (X 0 - U 0) * (V 1 - U 1) - (X 1 - U 1) * (V 0 - U 0) = 0 := by
      rcases hn with hn | hn
      · refine (mul_eq_zero.mp ?_).resolve_left hn
        linear_combination (V 1 - U 1) * (eX - eU) - (X 1 - U 1) * (eV - eU)
      · refine (mul_eq_zero.mp ?_).resolve_left hn
        linear_combination (X 0 - U 0) * (eV - eU) - (V 0 - U 0) * (eX - eU)
    have hw : (V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2 ≠ 0 := by
      intro h
      apply hUV
      have h0 : (V 0 - U 0) ^ 2 = 0 := by linarith [sq_nonneg (V 0 - U 0), sq_nonneg (V 1 - U 1)]
      have h1 : (V 1 - U 1) ^ 2 = 0 := by linarith [sq_nonneg (V 0 - U 0), sq_nonneg (V 1 - U 1)]
      have h0' := (pow_eq_zero_iff two_ne_zero).mp h0
      have h1' := (pow_eq_zero_iff two_ne_zero).mp h1
      exact pt_eq (by linarith) (by linarith)
    have hinv := mul_inv_cancel₀ hw
    refine ⟨((X 0 - U 0) * (V 0 - U 0) + (X 1 - U 1) * (V 1 - U 1)) *
      ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2)⁻¹, pt_eq ?_ ?_⟩
    · rw [lm]
      linear_combination (X 0 - U 0) * hinv - ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2)⁻¹ *
        (V 1 - U 1) * cross
    · rw [lm]
      linear_combination (X 1 - U 1) * hinv + ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2)⁻¹ *
        (V 0 - U 0) * cross


lemma memL {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {P R : EuclideanSpace ℝ (Fin 2)} (hP : P ∈ L) (hR : R ∈ L) (hPR : P ≠ R)
    (X : EuclideanSpace ℝ (Fin 2)) :
    X ∈ L ↔ (R 0 - P 0) * (X 1 - P 1) - (R 1 - P 1) * (X 0 - P 0) = 0 := by
  have hn : -(R 1 - P 1) ≠ 0 ∨ (R 0 - P 0) ≠ 0 := by
    by_contra h
    push_neg at h
    exact hPR (pt_eq (by linarith [h.2]) (by linarith [h.1]))
  rw [axis hL hPR hP hR hn (c := -(R 1 - P 1) * P 0 + (R 0 - P 0) * P 1) (by ring) (by ring)]
  constructor <;> intro h <;> linarith

lemma cz {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {X Y Z : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ L) (hY : Y ∈ L) (hZ : Z ∈ L) :
    (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) = 0 := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hX hY hZ
  obtain ⟨x, rfl⟩ := hX
  obtain ⟨y, rfl⟩ := hY
  obtain ⟨z, rfl⟩ := hZ
  simp only [lm]
  ring

end OMA.R52H1Proof

open OMA.R52H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R52.H1 := by
  intro S B hB A B₀ C P
  dsimp only
  intro hΔ hwA hwB hwC L₁ hL₁ L₂ hL₂ L₃ hL₃ M₁ hM₁ M₂ hM₂ M₃ hM₃ r₁ r₂ r₃ hA1 hP1 hD1 hB2 hP2 hE2
    hC3 hP3 hF3 hA4 hD4 hB5 hE5 hC6 hF6
  have l1 := cz (hB _ hL₁) hA1 hD1 hP1
  have l2 := cz (hB _ hL₂) hB2 hE2 hP2
  have l3 := cz (hB _ hL₃) hC3 hF3 hP3
  simp only [lm] at l1 l2 l3
  have l1' : (1 - r₁) * ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0)) - r₁ * ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)) = 0 := by linear_combination l1
  have l2' : ((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) - r₂ * (((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) + ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0))) = 0 := by linear_combination l2
  have l3' : ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)) - r₃ * (((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) + ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0))) = 0 := by linear_combination l3
  have hD : ((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) + ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)) + ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0)) = ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) := by ring
  have nBC : ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)) + ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0)) ≠ 0 := by
    intro h; apply hwC; linear_combination l1' + r₁ * h
  have nAC : ((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) + ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0)) ≠ 0 := by
    intro h; apply hwA; linear_combination l2' + r₂ * h
  have nAB : ((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) + ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)) ≠ 0 := by
    intro h; apply hwB; linear_combination l3' + r₃ * h
  have nAD : A ≠ AffineMap.lineMap B₀ C (1 - r₁) := by
    intro h
    apply hΔ
    have h0 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 0) h
    have h1 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 1) h
    simp only [lm] at h0 h1
    linear_combination (B₀ 1 - C 1) * h0 + (C 0 - B₀ 0) * h1
  have nBE : B₀ ≠ AffineMap.lineMap C A (1 - r₂) := by
    intro h
    apply hΔ
    have h0 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 0) h
    have h1 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 1) h
    simp only [lm] at h0 h1
    linear_combination (C 1 - A 1) * h0 - (C 0 - A 0) * h1
  have nCF : C ≠ AffineMap.lineMap A B₀ (1 - r₃) := by
    intro h
    apply hΔ
    have h0 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 0) h
    have h1 := congrArg (fun X : EuclideanSpace ℝ (Fin 2) => X 1) h
    simp only [lm] at h0 h1
    linear_combination (B₀ 0 - A 0) * h1 - (B₀ 1 - A 1) * h0
  have m1 := memL (hB _ hM₁) hA4 hD4 nAD
  have m2 := memL (hB _ hM₂) hB5 hE5 nBE
  have m3 := memL (hB _ hM₃) hC6 hF6 nCF
  simp only [lm] at m1 m2 m3
  have i1 : ∀ Q : EuclideanSpace ℝ (Fin 2), Q ∈ M₁ ↔ ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0)) * ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) - ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)) * ((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0)) = 0 := by
    intro Q
    rw [m1 Q]
    constructor
    · intro h
      linear_combination (((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)) + ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0))) * h + (((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0)) + ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0))) * l1'
    · intro h
      have k : (((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)) + ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0))) * ((B₀ 0 + (1 - r₁) * (C 0 - B₀ 0) - A 0) * (Q 1 - A 1) -
            (B₀ 1 + (1 - r₁) * (C 1 - B₀ 1) - A 1) * (Q 0 - A 0)) = 0 := by
        linear_combination h - (((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0)) + ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0))) * l1'
      have := (mul_eq_zero.mp k).resolve_left nBC
      linear_combination this
  have i2 : ∀ Q : EuclideanSpace ℝ (Fin 2), Q ∈ M₂ ↔ ((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) * ((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0)) + (((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) + ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0))) * ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) - ((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) = 0 := by
    intro Q
    rw [m2 Q]
    constructor
    · intro h
      linear_combination -(((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) + ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0))) * h - (((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) - ((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0))) * l2'
    · intro h
      have k : (((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) + ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0))) * ((C 0 + (1 - r₂) * (A 0 - C 0) - B₀ 0) * (Q 1 - B₀ 1) -
          (C 1 + (1 - r₂) * (A 1 - C 1) - B₀ 1) * (Q 0 - B₀ 0)) = 0 := by
        linear_combination -h - (((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) - ((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0))) * l2'
      have := (mul_eq_zero.mp k).resolve_left nAC
      linear_combination this
  have i3 : ∀ Q : EuclideanSpace ℝ (Fin 2), Q ∈ M₃ ↔ (((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) + ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0))) * ((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0)) + ((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) * ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) - ((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) * ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) = 0 := by
    intro Q
    rw [m3 Q]
    constructor
    · intro h
      linear_combination (((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) + ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0))) * h - (((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) - ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0))) * l3'
    · intro h
      have k : (((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) + ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0))) * ((A 0 + (1 - r₃) * (B₀ 0 - A 0) - C 0) * (Q 1 - C 1) -
          (A 1 + (1 - r₃) * (B₀ 1 - A 1) - C 1) * (Q 0 - C 0)) = 0 := by
        linear_combination h + (((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) - ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0))) * l3'
      have := (mul_eq_zero.mp k).resolve_left nAB
      linear_combination this
  clear l1 l2 l3 m1 m2 m3 l1' l2' l3' nBC nAC nAB
  generalize hDd : ((B₀ 0 - A 0) * (C 1 - A 1) - (B₀ 1 - A 1) * (C 0 - A 0)) = dd at *
  generalize ((C 0 - B₀ 0) * (P 1 - B₀ 1) - (C 1 - B₀ 1) * (P 0 - B₀ 0)) = wa at *
  generalize ((A 0 - C 0) * (P 1 - C 1) - (A 1 - C 1) * (P 0 - C 0)) = wb at *
  generalize ((B₀ 0 - A 0) * (P 1 - A 1) - (B₀ 1 - A 1) * (P 0 - A 0)) = wc at *
  -- two isotomic cevians meet only where E U = w_C w_A Δ and E V = w_A w_B Δ
  have meet : ∀ Q : EuclideanSpace ℝ (Fin 2), Q ∈ M₁ → Q ∈ M₂ →
      (wa * wb + wb * wc + wc * wa) * ((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0)) = wc * wa * dd ∧ (wa * wb + wb * wc + wc * wa) * ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) = wa * wb * dd := by
    intro Q h1 h2
    rw [i1] at h1
    rw [i2] at h2
    exact ⟨by linear_combination wc * h2 - (wa + wc) * h1,
      by linear_combination wb * h2 + wa * h1⟩
  have hprod : wc * wa * dd ≠ 0 := mul_ne_zero (mul_ne_zero hwC hwA) hΔ
  have exist : (wa * wb + wb * wc + wc * wa) ≠ 0 → ∃ K : EuclideanSpace ℝ (Fin 2), K ∈ M₁ ∧ K ∈ M₂ := by
    intro hE
    obtain ⟨K, hK0, hK1⟩ := mkpt
      (A 0 + wc * wa / (wa * wb + wb * wc + wc * wa) * (B₀ 0 - A 0) + wa * wb / (wa * wb + wb * wc + wc * wa) * (C 0 - A 0))
      (A 1 + wc * wa / (wa * wb + wb * wc + wc * wa) * (B₀ 1 - A 1) + wa * wb / (wa * wb + wb * wc + wc * wa) * (C 1 - A 1))
    have hUK : ((K 0 - A 0) * (C 1 - A 1) - (K 1 - A 1) * (C 0 - A 0)) = wc * wa / (wa * wb + wb * wc + wc * wa) * dd := by rw [hK0, hK1, ← hDd]; ring
    have hVK : ((B₀ 0 - A 0) * (K 1 - A 1) - (B₀ 1 - A 1) * (K 0 - A 0)) = wa * wb / (wa * wb + wb * wc + wc * wa) * dd := by rw [hK0, hK1, ← hDd]; ring
    refine ⟨K, ?_, ?_⟩
    · rw [i1, hUK, hVK]
      ring
    · rw [i2, hUK, hVK]
      linear_combination (wa * dd) * mul_inv_cancel₀ hE
  have third : ∀ Q : EuclideanSpace ℝ (Fin 2), Q ∈ M₁ → Q ∈ M₂ → (wa * wb + wb * wc + wc * wa) ≠ 0 → Q ∈ M₃ := by
    intro Q h1 h2 hE
    obtain ⟨eU, eV⟩ := meet Q h1 h2
    rw [i3]
    have k : (wa * wb + wb * wc + wc * wa) * ((wa + wb) * ((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0)) + wa * ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) - wa * dd) = 0 := by
      linear_combination (wa + wb) * eU + wa * eV
    exact (mul_eq_zero.mp k).resolve_left hE
  refine ⟨⟨fun hE Q hQ => ?_, fun h => ?_⟩, fun hE => ⟨?_, fun Q h1 h2 => ?_⟩⟩
  · obtain ⟨eU, -⟩ := meet Q hQ.1 hQ.2
    rw [hE, zero_mul] at eU
    exact hprod eU.symm
  · by_contra hE
    obtain ⟨K, hK1, hK2⟩ := exist hE
    exact h K ⟨hK1, hK2⟩
  · obtain ⟨K, hK1, hK2⟩ := exist hE
    exact ⟨K, hK1, hK2, third K hK1 hK2 hE⟩
  · obtain ⟨eU, eV⟩ := meet Q h1 h2
    have c1 : (C 0 - B₀ 0) * (Q 1 - B₀ 1) - (C 1 - B₀ 1) * (Q 0 - B₀ 0) =
        dd - ((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0)) - ((B₀ 0 - A 0) * (Q 1 - A 1) - (B₀ 1 - A 1) * (Q 0 - A 0)) := by rw [← hDd]; ring
    have c2 : (A 0 - C 0) * (Q 1 - C 1) - (A 1 - C 1) * (Q 0 - C 0) = ((Q 0 - A 0) * (C 1 - A 1) - (Q 1 - A 1) * (C 0 - A 0)) := by ring
    refine ⟨third Q h1 h2 hE, ?_, ?_, ?_⟩
    · rw [c1]; linear_combination -eU - eV
    · rw [c2]; linear_combination eU
    · linear_combination eV
