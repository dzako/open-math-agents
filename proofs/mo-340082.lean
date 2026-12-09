import OMAStatements.S_mo_340082
import Mathlib

namespace OMA.P_mo_340082

theorem modcase (a b p : ℕ) (hp : 0 < p) (ha : a < 2 * p) (hb : b < 2 * p)
    (h : a % p = b % p) : a = b ∨ a = b + p ∨ b = a + p := by
  have h1 : a / p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith)
  have h2 : b / p < 2 := (Nat.div_lt_iff_lt_mul hp).mpr (by linarith)
  have e1 := Nat.div_add_mod a p
  have e2 := Nat.div_add_mod b p
  have m1 := Nat.mod_lt a hp
  have m2 := Nat.mod_lt b hp
  obtain ⟨q1, hq1⟩ : ∃ q, a / p = q := ⟨_, rfl⟩
  obtain ⟨q2, hq2⟩ : ∃ q, b / p = q := ⟨_, rfl⟩
  rw [hq1] at h1 e1
  rw [hq2] at h2 e2
  interval_cases q1 <;> interval_cases q2 <;> omega

def s (p i : ℕ) : ℕ := if p % 2 = 1 ∨ 2 * i < p then i else i + 1

theorem s_lt (p i : ℕ) (hi : i + 2 ≤ p) : s p i < p := by
  unfold s; split_ifs <;> omega

theorem s_inj (p i i' : ℕ) (hi : i + 2 ≤ p) (hi' : i' + 2 ≤ p) (h : s p i = s p i') : i = i' := by
  unfold s at h; split_ifs at h <;> omega

theorem d_inj (p i i' : ℕ) (hi : i + 2 ≤ p) (hi' : i' + 2 ≤ p)
    (h : (i + s p i) % p = (i' + s p i') % p) : i = i' := by
  have hp : 0 < p := by omega
  have := modcase _ _ p hp (by have := s_lt p i hi; omega) (by have := s_lt p i' hi'; omega) h
  unfold s at this; split_ifs at this <;> omega

/-- The construction with fewer rows than columns. -/
theorem build (m n p : ℕ) (hmn : m < n) (hp : n ≤ p) :
    ∃ fill : Fin m → Fin n → Fin p,
      (∀ i, Function.Injective (fill i)) ∧
      (∀ j, Function.Injective (fun i => fill i j)) ∧
      ∀ k k' : ℕ, (hk : k < m) → (hk' : k' < m) → (hkn : k < n) → (hkn' : k' < n) →
        fill ⟨k, hk⟩ ⟨k, hkn⟩ = fill ⟨k', hk'⟩ ⟨k', hkn'⟩ → k = k' := by
  have hp0 : 0 < p := by omega
  refine ⟨fun i j => ⟨(j.val + s p i.val) % p, Nat.mod_lt _ hp0⟩, ?_, ?_, ?_⟩
  · intro i j j' h
    have h' : (j.val + s p i.val) % p = (j'.val + s p i.val) % p := congrArg Fin.val h
    have hs := s_lt p i.val (by omega)
    have := modcase _ _ p hp0 (by omega) (by omega) h'
    apply Fin.ext
    omega
  · intro j i i' h
    have h' : (j.val + s p i.val) % p = (j.val + s p i'.val) % p := congrArg Fin.val h
    have hs := s_lt p i.val (by omega)
    have hs' := s_lt p i'.val (by omega)
    have := modcase _ _ p hp0 (by omega) (by omega) h'
    apply Fin.ext
    apply s_inj p _ _ (by omega) (by omega)
    omega
  · intro k k' hk hk' _ _ h
    have h' : (k + s p k) % p = (k' + s p k') % p := congrArg Fin.val h
    exact d_inj p k k' (by omega) (by omega) h'

end OMA.P_mo_340082

open OMA.S_mo_340082 OMA.P_mo_340082 in
theorem OMA.solution : type_of% @OMA.S_mo_340082.main := by
  intro m n p hm hn hmn hp
  rcases lt_or_gt_of_ne hmn with h | h
  · obtain ⟨fill, h1, h2, h3⟩ := build m n p h (le_trans (le_max_right m n) hp)
    refine ⟨fill, h1, h2, ?_⟩
    intro k k' hkk
    apply Fin.ext
    have := h3 k.val k'.val (by have := k.2; have := min_le_left m n; omega)
      (by have := k'.2; have := min_le_left m n; omega)
      (by have := k.2; have := min_le_right m n; omega)
      (by have := k'.2; have := min_le_right m n; omega) hkk
    exact this
  · obtain ⟨fill, h1, h2, h3⟩ := build n m p h (le_trans (le_max_left m n) hp)
    refine ⟨fun i j => fill j i, h2, h1, ?_⟩
    intro k k' hkk
    apply Fin.ext
    have := h3 k.val k'.val (by have := k.2; have := min_le_right m n; omega)
      (by have := k'.2; have := min_le_right m n; omega)
      (by have := k.2; have := min_le_left m n; omega)
      (by have := k'.2; have := min_le_left m n; omega) hkk
    exact this
