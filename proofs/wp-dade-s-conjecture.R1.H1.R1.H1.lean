import OMAReductions.R_wp_dade_s_conjecture_R1_H1_R1
import Mathlib

/-!
Complete proof of OMA.R_wp_dade_s_conjecture_R1_H1_R1.H1: Dade's conjecture in the regime of
finite nilpotent groups (Group.IsNilpotent G) with 1 <= padicValNat p (Nat.card G) and trivial
p-core (TrivialPCore p).

In any finite nilpotent group G, every Sylow p-subgroup S is normal in G (by the Frattini-Sylow
normality theorem for finite nilpotent groups). Since 1 <= padicValNat p (Nat.card G), p divides
Nat.card G, so S is nontrivial (S != bot). On the other hand, TrivialPCore p forces every normal
p-subgroup of G to be trivial, yielding S = bot, a contradiction.
-/

open OMA.S_wp_dade_s_conjecture

private lemma false_of_isNilpotent_of_trivialPCore {G : Type} [Group G] [Finite G]
    (hnil : Group.IsNilpotent G) {p : ℕ} (hp : p.Prime)
    (hval : 1 ≤ padicValNat p (Nat.card G)) (hcore : TrivialPCore (G := G) p) :
    False := by
  have : Group.IsNilpotent G := hnil
  have : Fact p.Prime := ⟨hp⟩
  let S : Sylow p G := Classical.arbitrary (Sylow p G)
  have hS_bot : (S : Subgroup G) = ⊥ := hcore (S : Subgroup G) inferInstance S.isPGroup'
  have hdvd : p ∣ Nat.card G := by
    simpa using (padicValNat_dvd_iff_le (Nat.card_pos (α := G)).ne').mpr hval
  exact S.ne_bot_of_dvd_card hdvd hS_bot

theorem OMA.solution : OMA.R_wp_dade_s_conjecture_R1_H1_R1.H1 := by
  intro G _ _ hnil p hp hval hcore
  exact False.elim (false_of_isNilpotent_of_trivialPCore hnil hp hval hcore)
