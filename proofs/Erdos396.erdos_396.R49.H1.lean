import OMAReductions.R_Erdos396_erdos_396_R49
import Mathlib

-- Step Erdos396.erdos_396.R49.H1: hypothesis H1 of reduction Erdos396.erdos_396.R49

/-!
# Erdos396.erdos_396.R49.H1

`n.descFactorial (k + 1) = (k + 1)! * n.choose (k + 1)`, so divisibility of the central binomial by
the product splits through `Nat.dvd_div_iff_mul_dvd`. If `((k + 1)!) ^ 2 ∣ n - (k + 1)` then each
factor `n - j` is `≡ k + 1 - j`, so `n.descFactorial (k + 1) ≡ (k + 1)!` modulo `((k + 1)!) ^ 2`;
cancelling `(k + 1)!` gives `n.choose (k + 1) ≡ 1` modulo `(k + 1)!`, hence coprimality, the
roughness of the binomial coefficient, and the split of divisibility into coprime factors.
-/

namespace E396R49

theorem desc_mod (k n T : ℕ) (hT : n - (k + 1) = T) (M : ℕ) (hM : M ∣ T) (hkn : k + 1 ≤ n) :
    ∀ j, j ≤ k + 1 → n.descFactorial j ≡ (k + 1).descFactorial j [MOD M] := by
  intro j
  induction j with
  | zero => intro _; simp [Nat.ModEq]
  | succ j ih =>
    intro hj
    rw [Nat.descFactorial_succ, Nat.descFactorial_succ]
    refine Nat.ModEq.mul ?_ (ih (by omega))
    obtain ⟨t, rfl⟩ := hM
    have e : n - j = (k + 1 - j) + M * t := by omega
    rw [e]
    exact Nat.add_mul_mod_self_left _ _ _

theorem cop (k n : ℕ) (hkn : k + 1 < n) (hd : ((k + 1).factorial) ^ 2 ∣ n - (k + 1)) :
    Nat.Coprime (n.choose (k + 1)) ((k + 1).factorial) := by
  set F := (k + 1).factorial with hF
  have hFpos : 0 < F := Nat.factorial_pos _
  have h1 := desc_mod k n (n - (k + 1)) rfl (F ^ 2) hd (by omega) (k + 1) le_rfl
  rw [Nat.descFactorial_self, Nat.descFactorial_eq_factorial_mul_choose, ← hF] at h1
  unfold Nat.ModEq at h1
  rw [sq, Nat.mul_mod_mul_left] at h1
  have h2 : F % (F * F) = F * (1 % F) := by
    rw [← Nat.mul_mod_mul_left, mul_one]
  rw [h2] at h1
  have h3 : n.choose (k + 1) % F = 1 % F := Nat.eq_of_mul_eq_mul_left hFpos h1
  have h4 : n.choose (k + 1) ≡ 1 [MOD F] := h3
  have h5 := h4.gcd_eq
  rw [Nat.gcd_one_left] at h5
  exact h5

end E396R49

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R49.H1 := by
  refine ⟨fun k n hkn => ⟨Nat.descFactorial_eq_factorial_mul_choose n (k + 1), ?_⟩,
    fun k n hkn hd => ?_⟩
  · rw [Nat.descFactorial_eq_factorial_mul_choose]
    constructor
    · intro h
      have hF : (k + 1).factorial ∣ n.centralBinom := (Dvd.intro _ rfl).trans h
      exact ⟨hF, (Nat.dvd_div_iff_mul_dvd hF).mpr h⟩
    · rintro ⟨hF, hC⟩
      exact (Nat.dvd_div_iff_mul_dvd hF).mp hC
  · have hc := E396R49.cop k n hkn hd
    refine ⟨fun p hp hpd => ?_, hc, ?_⟩
    · by_contra hle
      push_neg at hle
      have hpF : p ∣ (k + 1).factorial := Nat.dvd_factorial hp.pos hle
      have hcp : Nat.Coprime p ((k + 1).factorial) := Nat.Coprime.coprime_dvd_left hpd hc
      have := Nat.Coprime.eq_one_of_dvd hcp hpF
      exact hp.one_lt.ne' this
    · rw [Nat.descFactorial_eq_factorial_mul_choose]
      constructor
      · intro h
        exact ⟨dvd_of_mul_right_dvd h, dvd_of_mul_left_dvd h⟩
      · rintro ⟨hF, hC⟩
        exact Nat.Coprime.mul_dvd_of_dvd_of_dvd hc.symm hF hC
