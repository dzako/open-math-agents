import OMAStatements.S_mo_258066
import Mathlib

open OMA.S_mo_258066

namespace OMA.H_mo_258066

/-- values 5, 5, 8 on residues 0, 1, 2, shifted by multiples of 3 -/
def F (x : ℕ) : ℕ := x - x % 3 + 5 + 3 * (x % 3 / 2)

/-- values 5, 8, 8 on residues 0, 1, 2, shifted by multiples of 3 -/
def G (x : ℕ) : ℕ := x - x % 3 + 5 + 3 * ((x % 3 + 2) / 3)

theorem kupF : Kup 3 F := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a; unfold F; omega
  · intro a b hab; unfold F; omega
  · intro a; unfold F; omega
  · unfold F; norm_num

theorem kupG : Kup 3 G := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a; unfold G; omega
  · intro a b hab; unfold G; omega
  · intro a; unfold G; omega
  · unfold G; norm_num

theorem res (a : ℕ) : F a % 3 = G a % 3 := by
  unfold F G; omega

theorem noPD : ∀ x y j, PD F x y j → x % 3 = 2 → y = x + 3 → False := by
  intro x y j h
  induction h with
  | proj a =>
    intro ha hy
    unfold F at hy
    omega
  | step h1 h2 h3 ih =>
    intro ha hy
    apply ih
    · omega
    · unfold F; omega

theorem inv {H : ℕ → ℕ} : ∀ x y m, PD H x y m →
    m = 0 ∨ ∃ j, m = j + 1 ∧ x < y ∧ y < H x ∧ PD H y (H x) j := by
  intro x y m h
  cases h with
  | proj => left; rfl
  | step h1 h2 h3 => right; exact ⟨_, rfl, h1, h2, h3⟩

theorem boundF : Bound F 1 := by
  intro a b k h
  rcases inv a b k h with rfl | ⟨j, rfl, h1, h2, h3⟩
  · omega
  rcases inv b (F a) j h3 with rfl | ⟨j', rfl, h4, h5, h6⟩
  · omega
  exfalso
  have hb : F b ≤ F (F a - 1) := kupF.2.1 (by omega)
  have e1 : F b = F a + 3 := by
    unfold F at hb h5 ⊢
    omega
  exact noPD (F a) (F b) j' h6 (by unfold F; omega) e1

theorem notBoundG : ¬ Bound G 1 := by
  intro h
  have e0 : G 0 = 5 := by unfold G; norm_num
  have e4 : G 4 = 11 := by unfold G; norm_num
  have e5 : G 5 = 11 := by unfold G; norm_num
  have p0 : PD G 5 (G 5) 0 := PD.proj 5
  rw [e5, ← e4] at p0
  have p1 : PD G 4 (G 0) 1 := PD.step (by rw [e0]; norm_num) (by rw [e0, e4]; norm_num) (by
    rw [e0]; exact p0)
  have p2 : PD G 0 4 2 := PD.step (by norm_num) (by rw [e0]; norm_num) p1
  have := h 0 4 2 p2
  omega

end OMA.H_mo_258066

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_258066.main) := by
  intro h
  have := h 3 (by norm_num) OMA.H_mo_258066.F OMA.H_mo_258066.G OMA.H_mo_258066.kupF
    OMA.H_mo_258066.kupG OMA.H_mo_258066.res 1
  exact OMA.H_mo_258066.notBoundG (this.1 OMA.H_mo_258066.boundF)
