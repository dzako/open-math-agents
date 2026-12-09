import OMAStatements.S_mo_319896
import Mathlib.Tactic

/-!
# Proof for mo-319896: Hurwitz braid relations from self-distributivity

Verifies the Yang–Baxter (braid) relation `s_i ∘ s_{i+1} ∘ s_i = s_{i+1} ∘ s_i ∘ s_{i+1}`
and far commutativity `s_i ∘ s_j = s_j ∘ s_i` (`i + 2 ≤ j`) coordinatewise on `Fin n → X`
for any left self-distributive operation `op x (op y z) = op (op x y) (op x z)`.
-/

namespace OMA.P_mo_319896

open OMA.S_mo_319896

private lemma s_at_0 {X : Type} (op : X → X → X) {n : ℕ} (i : ℕ) (h : i + 1 < n)
    (x : Fin n → X) {k : Fin n} (hk : k.val = i) :
    s op i h x k = op (x ⟨i, by omega⟩) (x ⟨i + 1, h⟩) := by
  simp [s, hk]

private lemma s_at_1 {X : Type} (op : X → X → X) {n : ℕ} (i : ℕ) (h : i + 1 < n)
    (x : Fin n → X) {k : Fin n} (hk : k.val = i + 1) :
    s op i h x k = x ⟨i, by omega⟩ := by
  simp only [s, hk]
  split_ifs with h1 <;> first | exfalso; omega | rfl

private lemma s_at_ne {X : Type} (op : X → X → X) {n : ℕ} (i : ℕ) (h : i + 1 < n)
    (x : Fin n → X) {k : Fin n} (hk1 : k.val ≠ i) (hk2 : k.val ≠ i + 1) :
    s op i h x k = x k := by
  simp [s, hk1, hk2]

end OMA.P_mo_319896

/-- Proof of `OMA.S_mo_319896.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_319896.main := by
  intro X op hop n
  open OMA.P_mo_319896 OMA.S_mo_319896 in
  constructor
  · intro i h x
    let y₁ := s op i (by omega) x
    let y₂ := s op (i + 1) h y₁
    let z₁ := s op (i + 1) h x
    let z₂ := s op i (by omega) z₁
    have hy₁0 : y₁ ⟨i, by omega⟩ = op (x ⟨i, by omega⟩) (x ⟨i + 1, by omega⟩) :=
      s_at_0 op i _ x rfl
    have hy₁1 : y₁ ⟨i + 1, by omega⟩ = x ⟨i, by omega⟩ :=
      s_at_1 op i _ x rfl
    have hy₁2 : y₁ ⟨i + 2, h⟩ = x ⟨i + 2, h⟩ :=
      s_at_ne op i _ x (by dsimp; omega) (by dsimp; omega)
    have hy₂0 : y₂ ⟨i, by omega⟩ = y₁ ⟨i, by omega⟩ :=
      s_at_ne op (i + 1) _ y₁ (by dsimp; omega) (by dsimp; omega)
    have hy₂1 : y₂ ⟨i + 1, by omega⟩ = op (y₁ ⟨i + 1, by omega⟩) (y₁ ⟨i + 2, h⟩) :=
      s_at_0 op (i + 1) _ y₁ rfl
    have hy₂2 : y₂ ⟨i + 2, h⟩ = y₁ ⟨i + 1, by omega⟩ :=
      s_at_1 op (i + 1) _ y₁ rfl
    have hz₁0 : z₁ ⟨i, by omega⟩ = x ⟨i, by omega⟩ :=
      s_at_ne op (i + 1) _ x (by dsimp; omega) (by dsimp; omega)
    have hz₁1 : z₁ ⟨i + 1, by omega⟩ = op (x ⟨i + 1, by omega⟩) (x ⟨i + 2, h⟩) :=
      s_at_0 op (i + 1) _ x rfl
    have hz₁2 : z₁ ⟨i + 2, h⟩ = x ⟨i + 1, by omega⟩ :=
      s_at_1 op (i + 1) _ x rfl
    have hz₂0 : z₂ ⟨i, by omega⟩ = op (z₁ ⟨i, by omega⟩) (z₁ ⟨i + 1, by omega⟩) :=
      s_at_0 op i _ z₁ rfl
    have hz₂1 : z₂ ⟨i + 1, by omega⟩ = z₁ ⟨i, by omega⟩ :=
      s_at_1 op i _ z₁ rfl
    have hz₂2 : z₂ ⟨i + 2, h⟩ = z₁ ⟨i + 2, h⟩ :=
      s_at_ne op i _ z₁ (by dsimp; omega) (by dsimp; omega)
    ext k
    by_cases hk0 : k.val = i
    · have hk_eq : k = ⟨i, by omega⟩ := Fin.ext hk0
      rw [hk_eq]
      change s op i (by omega) y₂ ⟨i, by omega⟩ = s op (i + 1) h z₂ ⟨i, by omega⟩
      rw [s_at_0 op i _ y₂ rfl, s_at_ne op (i + 1) h z₂ (by dsimp; omega) (by dsimp; omega),
        hy₂0, hy₂1, hy₁0, hy₁1, hy₁2, hz₂0, hz₁0, hz₁1]
      exact (hop _ _ _).symm
    · by_cases hk1 : k.val = i + 1
      · have hk_eq : k = ⟨i + 1, by omega⟩ := Fin.ext hk1
        rw [hk_eq]
        change s op i (by omega) y₂ ⟨i + 1, by omega⟩ = s op (i + 1) h z₂ ⟨i + 1, by omega⟩
        rw [s_at_1 op i _ y₂ rfl, s_at_0 op (i + 1) h z₂ rfl,
          hy₂0, hy₁0, hz₂1, hz₂2, hz₁0, hz₁2]
      · by_cases hk2 : k.val = i + 2
        · have hk_eq : k = ⟨i + 2, h⟩ := Fin.ext hk2
          rw [hk_eq]
          change s op i (by omega) y₂ ⟨i + 2, h⟩ = s op (i + 1) h z₂ ⟨i + 2, h⟩
          rw [s_at_ne op i _ y₂ (by dsimp; omega) (by dsimp; omega), s_at_1 op (i + 1) h z₂ rfl,
            hy₂2, hy₁1, hz₂1, hz₁0]
        · simp only [s_at_ne _ i _ _ hk0 hk1, s_at_ne _ (i + 1) _ _ hk1 hk2]
  · intro i j hi hj x hij
    ext k
    by_cases hki : k.val = i
    · have hk_eq : k = ⟨i, by omega⟩ := Fin.ext hki
      rw [hk_eq, s_at_0 op i hi _ rfl,
        s_at_ne op j hj _ (by dsimp; omega) (by dsimp; omega),
        s_at_ne op j hj _ (by dsimp; omega) (by dsimp; omega),
        s_at_ne op j hj _ (by dsimp; omega) (by dsimp; omega),
        s_at_0 op i hi _ rfl]
    · by_cases hki1 : k.val = i + 1
      · have hk_eq : k = ⟨i + 1, hi⟩ := Fin.ext hki1
        rw [hk_eq, s_at_1 op i hi _ rfl,
          s_at_ne op j hj _ (by dsimp; omega) (by dsimp; omega),
          s_at_ne op j hj _ (by dsimp; omega) (by dsimp; omega),
          s_at_1 op i hi _ rfl]
      · by_cases hkj : k.val = j
        · have hk_eq : k = ⟨j, by omega⟩ := Fin.ext hkj
          rw [hk_eq,
            s_at_ne op i hi _ (by dsimp; omega) (by dsimp; omega),
            s_at_0 op j hj _ rfl,
            s_at_0 op j hj _ rfl,
            s_at_ne op i hi _ (by dsimp; omega) (by dsimp; omega),
            s_at_ne op i hi _ (by dsimp; omega) (by dsimp; omega)]
        · by_cases hkj1 : k.val = j + 1
          · have hk_eq : k = ⟨j + 1, hj⟩ := Fin.ext hkj1
            rw [hk_eq,
              s_at_ne op i hi _ (by dsimp; omega) (by dsimp; omega),
              s_at_1 op j hj _ rfl,
              s_at_1 op j hj _ rfl,
              s_at_ne op i hi _ (by dsimp; omega) (by dsimp; omega)]
          · simp only [s_at_ne _ i hi _ hki hki1, s_at_ne _ j hj _ hkj hkj1]
