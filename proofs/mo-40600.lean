import OMAStatements.S_mo_40600
import Mathlib

namespace OMA.P_mo_40600
open OMA.S_mo_40600

def R : Fin 10 → Fin 10 → Bool := ![![true, true, true, true, true, true, true, true, true, true],
  ![false, true, false, false, false, false, false, false, false, false],
  ![false, true, true, false, true, true, false, true, true, true],
  ![false, true, false, true, true, false, true, true, true, true],
  ![false, true, false, false, true, false, false, false, true, true],
  ![false, true, false, false, false, true, false, true, true, false],
  ![false, true, false, false, false, false, true, true, false, true],
  ![false, true, false, false, false, false, false, true, false, false],
  ![false, true, false, false, false, false, false, false, true, false],
  ![false, true, false, false, false, false, false, false, false, true]]

def rk : Fin 10 → ℕ := ![0, 4, 1, 1, 2, 2, 2, 3, 3, 3]

theorem p1 : ∀ a, R a a = true := by decide
theorem p2 : ∀ a b, R a b = true → R b a = true → a = b := by decide
theorem p3 : ∀ a b c, R a b = true → R b c = true → R a c = true := by decide +kernel
theorem p4 : ∀ a, R 0 a = true ∧ R a 1 = true := by decide
theorem p5 : ∀ a b, Covers R a b → rk b = rk a + 1 := by unfold Covers; decide +kernel
theorem p6 : ∀ z x y, x ≠ y → Covers R z x → Covers R z y →
    ∃ w, Covers R x w ∧ Covers R y w := by unfold Covers; decide +kernel
theorem p7 : ∀ a b c d, a ≠ b → c ≠ d →
    Covers R a c → Covers R a d → Covers R b c → ¬ Covers R b d := by unfold Covers; decide +kernel
theorem p8 : ∃ a b, ∀ j, R a j = true → R b j = true →
    ∃ k, R a k = true ∧ R b k = true ∧ R j k = false := by decide +kernel

end OMA.P_mo_40600

open OMA.P_mo_40600 in
theorem OMA.solution : type_of% @OMA.S_mo_40600.main :=
  ⟨R, rk, p1, p2, p3, p4, p5, p6, p7, p8⟩
