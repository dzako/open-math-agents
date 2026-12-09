import OMAReductions.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1

/-!
# Proof of `BealConjecture.beal_conjecture.R1.H1.R1.H2.R1.H1`

Certifies the vanishing of the Frobenius trace norm `traceNorm l chart 1 = 0` at the four
singular/supersingular charts `(11, 2)`, `(19, 1)`, `(29, 1)`, and `(29, 2)`, and shows from
`a.Coprime b`, `0 < p`, and `a^5 + b^p = c^3` that any prime `l` dividing `a` or `c` cannot
divide `b` (and if `l ∣ c`, then `¬ l ∣ a`), yielding the `fits` witnesses at `t = 1`.
-/

namespace OMA.BealTraceNormVanishH1

private lemma not_dvd_b_of_dvd_a {a b l : Nat} (hl : l.Prime) (hab : a.Coprime b)
    (hla : l ∣ a) : ¬ l ∣ b := by
  intro hlb
  exact hl.not_dvd_one (hab ▸ Nat.dvd_gcd hla hlb)

private lemma not_dvd_ab_of_dvd_c {a b c p l : Nat} (hl : l.Prime) (hp : 0 < p)
    (hab : a.Coprime b) (heq : a ^ 5 + b ^ p = c ^ 3) (hlc : l ∣ c) :
    ¬ l ∣ a ∧ ¬ l ∣ b := by
  have hc3 : l ∣ c ^ 3 := dvd_pow hlc (by decide)
  constructor
  · intro hla
    have ha5 : l ∣ a ^ 5 := dvd_pow hla (by decide)
    have hbp : l ∣ b ^ p := by
      have hsub : l ∣ c ^ 3 - a ^ 5 := Nat.dvd_sub hc3 ha5
      have hrew : c ^ 3 - a ^ 5 = b ^ p := by omega
      rwa [hrew] at hsub
    exact not_dvd_b_of_dvd_a hl hab hla (hl.dvd_of_dvd_pow hbp)
  · intro hlb
    have hbp : l ∣ b ^ p := dvd_pow hlb (Nat.ne_of_gt hp)
    have ha5 : l ∣ a ^ 5 := by
      have hsub : l ∣ c ^ 3 - b ^ p := Nat.dvd_sub hc3 hbp
      have hrew : c ^ 3 - b ^ p = a ^ 5 := by omega
      rwa [hrew] at hsub
    exact not_dvd_b_of_dvd_a hl hab (hl.dvd_of_dvd_pow ha5) hlb

end OMA.BealTraceNormVanishH1

open OMA.BealTraceNormVanishH1 in
theorem OMA.solution : OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1.H1 := by
  unfold OMA.R_BealConjecture_beal_conjecture_R1_H1_R1_H2_R1.H1
  intro traceNorm fits a b c p hp hab heq h1119 h29
  have hz11 : traceNorm 11 2 1 = 0 := by
    dsimp only [traceNorm]
    decide +kernel
  have hz19 : traceNorm 19 1 1 = 0 := by
    dsimp only [traceNorm]
    decide +kernel
  have hz29_1 : traceNorm 29 1 1 = 0 := by
    dsimp only [traceNorm]
    decide +kernel
  have hz29_2 : traceNorm 29 2 1 = 0 := by
    dsimp only [traceNorm]
    decide +kernel
  have h11 : Nat.Prime 11 := by decide
  have h19 : Nat.Prime 19 := by decide
  have h29p : Nat.Prime 29 := by decide
  constructor
  · rcases h1119 with h11c | h19a
    · left
      obtain ⟨h11na, h11nb⟩ := not_dvd_ab_of_dvd_c h11 hp hab heq h11c
      dsimp only [fits]
      rw [if_neg h11nb]
      refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · rw [if_pos (Or.inr h11c)]
        decide
      · rw [if_neg h11na, if_pos h11c, hz11]
        exact dvd_zero _
    · right
      have h19nb := not_dvd_b_of_dvd_a h19 hab h19a
      dsimp only [fits]
      rw [if_neg h19nb]
      refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · rw [if_pos (Or.inl h19a)]
        decide
      · rw [if_pos h19a, hz19]
        exact dvd_zero _
  · rcases h29p.dvd_mul.mp h29 with h29a | h29c
    · have h29nb := not_dvd_b_of_dvd_a h29p hab h29a
      dsimp only [fits]
      rw [if_neg h29nb]
      refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · rw [if_pos (Or.inl h29a)]
        decide
      · rw [if_pos h29a, hz29_1]
        exact dvd_zero _
    · obtain ⟨h29na, h29nb⟩ := not_dvd_ab_of_dvd_c h29p hp hab heq h29c
      dsimp only [fits]
      rw [if_neg h29nb]
      refine ⟨⟨1, by decide⟩, ?_, ?_⟩
      · rw [if_pos (Or.inr h29c)]
        decide
      · rw [if_neg h29na, if_pos h29c, hz29_2]
        exact dvd_zero _
