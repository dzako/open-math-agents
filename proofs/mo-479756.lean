import OMAStatements.S_mo_479756
import Mathlib
open OMA.S_mo_479756
theorem OMA.solution : type_of% @OMA.S_mo_479756.main := by
  intro d q hd hq χ hχ a ha
  have : NeZero d := ⟨hd.ne'⟩
  have key N : passes (fun p i => a p i * χ (p : ZMod q)) N ↔ 0 < N ∧ ∀ p : ℕ, p.Prime → p ∣ q → p ∣ N := and_congr_right fun _ => forall₂_congr fun p hp => by
    simp [ha p hp, MulChar.apply_ne_zero_iff, ZMod.isUnit_iff_coprime, hp.coprime_iff_not_dvd, not_imp_not]
  exact ⟨key, (key _).2 ⟨by positivity, fun p hp h => h.trans (dvd_pow_self q hd.ne')⟩, (key _).2 ⟨by positivity, fun p hp h => (h.trans (dvd_pow_self q hd.ne')).trans (dvd_mul_left _ _)⟩, by have := pow_pos hq d; omega⟩
