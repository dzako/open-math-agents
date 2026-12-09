import OMAStatements.S_mo_468831
import Mathlib

open Matrix MvPolynomial OMA.S_mo_468831

namespace OMA.P_mo_468831

lemma rank1 {K : Type*} [Field K] {α β : Type*} (G : α → β → K)
    (h : ∀ i i' j j', G i j * G i' j' - G i j' * G i' j = 0) :
    ∃ (u : α → K) (v : β → K), ∀ i j, G i j = u i * v j := by
  by_cases hz : ∀ i j, G i j = 0
  · exact ⟨fun _ => 0, fun _ => 0, fun i j => by simp [hz i j]⟩
  · push Not at hz
    obtain ⟨i0, j0, h0⟩ := hz
    refine ⟨fun i => G i j0, fun j => G i0 j / G i0 j0, fun i j => ?_⟩
    have := h i i0 j j0
    field_simp
    linear_combination this

lemma part1 {K : Type*} [Field K] {r s : ℕ}
    (A' : Matrix (Position r s) (Position r s) K) :
    (∃ P : (Matrix (Position r s) (Position r s) K)ˣ,
      ∃ B : Matrix (Fin r) (Fin r) K, ∃ D : Matrix (Fin s) (Fin s) K,
        ∀ i j, flatten ((↑P⁻¹ : Matrix _ _ K) * A' * (↑P : Matrix _ _ K)) i j =
          B i.1 i.2 * D j.1 j.2) ↔
      (zeroLocus K (Ideal.span (equations A'))).Nonempty := by
  -- the polynomial matrices
  set Pm : Matrix (Position r s) (Position r s) (MvPolynomial (Variables r s) K) :=
    fun i j => X (.inl (i, j)) with hPm
  set Qm : Matrix (Position r s) (Position r s) (MvPolynomial (Variables r s) K) :=
    fun i j => X (.inr (i, j)) with hQm
  have heqs : equations A' = {p | (∃ i j, p = (Pm * Qm - 1) i j) ∨ (∃ i j, p = (Qm * Pm - 1) i j) ∨
      ∃ i i' j j', p = flatten (Qm * A'.map C * Pm) i j * flatten (Qm * A'.map C * Pm) i' j' -
        flatten (Qm * A'.map C * Pm) i j' * flatten (Qm * A'.map C * Pm) i' j} := rfl
  -- evaluation facts
  have hev : ∀ (x : Variables r s → K) (M : Matrix (Position r s) (Position r s)
      (MvPolynomial (Variables r s) K)) i j,
      aeval x (M i j) = ((aeval x : MvPolynomial (Variables r s) K →ₐ[K] K).toRingHom.mapMatrix M) i j :=
    fun _ _ _ _ => rfl
  have hP : ∀ x : Variables r s → K,
      (aeval x : MvPolynomial (Variables r s) K →ₐ[K] K).toRingHom.mapMatrix Pm =
        fun i j => x (.inl (i, j)) := by
    intro x; ext i j; show (aeval x) (X (Sum.inl (i, j))) = x (Sum.inl (i, j)); simp
  have hQ : ∀ x : Variables r s → K,
      (aeval x : MvPolynomial (Variables r s) K →ₐ[K] K).toRingHom.mapMatrix Qm =
        fun i j => x (.inr (i, j)) := by
    intro x; ext i j; show (aeval x) (X (Sum.inr (i, j))) = x (Sum.inr (i, j)); simp
  have hA : ∀ x : Variables r s → K,
      (aeval x : MvPolynomial (Variables r s) K →ₐ[K] K).toRingHom.mapMatrix (A'.map C) = A' := by
    intro x; ext i j; simp
  rw [zeroLocus_span, heqs]
  constructor
  · rintro ⟨P, B, D, hBD⟩
    set x : Variables r s → K := Sum.elim (fun ij => (↑P : Matrix (Position r s) (Position r s) K) ij.1 ij.2)
      (fun ij => (↑P⁻¹ : Matrix (Position r s) (Position r s) K) ij.1 ij.2) with hxdef
    refine ⟨x, ?_⟩
    have hP' : (aeval x : MvPolynomial (Variables r s) K →ₐ[K] K).toRingHom.mapMatrix Pm =
        (↑P : Matrix (Position r s) (Position r s) K) := by
      ext i j; show (aeval x) (X (Sum.inl (i, j))) = _; simp [hxdef]
    have hQ' : (aeval x : MvPolynomial (Variables r s) K →ₐ[K] K).toRingHom.mapMatrix Qm =
        (↑P⁻¹ : Matrix (Position r s) (Position r s) K) := by
      ext i j; show (aeval x) (X (Sum.inr (i, j))) = _; simp [hxdef]
    rintro p (⟨i, j, rfl⟩ | ⟨i, j, rfl⟩ | ⟨i, i', j, j', rfl⟩)
    · rw [hev, map_sub, map_mul, map_one, hP', hQ', P.mul_inv, sub_self]; rfl
    · rw [hev, map_sub, map_mul, map_one, hP', hQ', P.inv_mul, sub_self]; rfl
    · simp only [flatten, map_sub, map_mul]
      rw [hev, hev, hev, hev]
      simp only [map_mul, hP', hQ', hA]
      have h1 := hBD i j
      have h2 := hBD i' j'
      have h3 := hBD i j'
      have h4 := hBD i' j
      simp only [flatten] at h1 h2 h3 h4
      rw [h1, h2, h3, h4]
      ring
  · rintro ⟨x, hx⟩
    have hx1 : ∀ i j, aeval x ((Pm * Qm - 1) i j) = 0 := fun i j => hx _ (Or.inl ⟨i, j, rfl⟩)
    have hx2 : ∀ i j, aeval x ((Qm * Pm - 1) i j) = 0 :=
      fun i j => hx _ (Or.inr (Or.inl ⟨i, j, rfl⟩))
    have hx3 : ∀ i i' j j', aeval x (flatten (Qm * A'.map C * Pm) i j *
        flatten (Qm * A'.map C * Pm) i' j' -
        flatten (Qm * A'.map C * Pm) i j' * flatten (Qm * A'.map C * Pm) i' j) = 0 :=
      fun i i' j j' => hx _ (Or.inr (Or.inr ⟨i, i', j, j', rfl⟩))
    set P0 : Matrix (Position r s) (Position r s) K := fun i j => x (.inl (i, j)) with hP0
    set Q0 : Matrix (Position r s) (Position r s) K := fun i j => x (.inr (i, j)) with hQ0
    have hPQ : P0 * Q0 = 1 := by
      ext i j
      have := hx1 i j
      rw [hev, map_sub, map_mul, map_one, hP, hQ] at this
      exact sub_eq_zero.mp this
    have hQP : Q0 * P0 = 1 := by
      ext i j
      have := hx2 i j
      rw [hev, map_sub, map_mul, map_one, hP, hQ] at this
      exact sub_eq_zero.mp this
    let U : (Matrix (Position r s) (Position r s) K)ˣ := ⟨P0, Q0, hPQ, hQP⟩
    have hmin : ∀ i i' j j', flatten (Q0 * A' * P0) i j * flatten (Q0 * A' * P0) i' j' -
        flatten (Q0 * A' * P0) i j' * flatten (Q0 * A' * P0) i' j = 0 := by
      intro i i' j j'
      have := hx3 i i' j j'
      simp only [flatten, map_sub, map_mul] at this
      rw [hev, hev, hev, hev] at this
      simp only [map_mul, hP, hQ, hA] at this
      exact this
    obtain ⟨u, v, huv⟩ := rank1 (flatten (Q0 * A' * P0)) hmin
    refine ⟨U, fun a b => u (a, b), fun c d => v (c, d), fun i j => ?_⟩
    exact huv i j

end OMA.P_mo_468831

theorem OMA.solution : type_of% @OMA.S_mo_468831.main := by
  intro K _ n A r s e _ _ A' splits
  have h1 : splits ↔ (zeroLocus K (Ideal.span (equations A'))).Nonempty :=
    OMA.P_mo_468831.part1 A'
  refine ⟨h1, ?_⟩
  intro _
  rw [h1]
  constructor
  · rintro ⟨x, hx⟩ htop
    rw [htop, zeroLocus_top] at hx
    exact hx
  · intro hne
    obtain ⟨J, hJ, hIJ⟩ := Ideal.exists_le_maximal _ hne
    obtain ⟨x, hx⟩ := eq_vanishingIdeal_singleton_of_isMaximal K hJ
    refine ⟨x, ?_⟩
    rw [mem_zeroLocus_iff]
    intro p hp
    have : p ∈ vanishingIdeal K {x} := hx ▸ hIJ hp
    rw [mem_vanishingIdeal_singleton_iff] at this
    exact this
