import OMAStatements.S_mo_292734
import Mathlib

/-!
The index of `H` divides `|G| = p ^ n`, so it is `p ^ k`. Since `H` is central, conjugates of
powers of `g` lying in `H` equal those powers, so `MonoidHom.transfer_eq_pow` gives
transfer g = g ^ index. The range statement follows, and if the exponent divides `p ^ k` every
`g ^ (p ^ k)` is trivial.
-/

open scoped IsMulCommutative in
theorem OMA.solution : type_of% @OMA.S_mo_292734.main := by
  intro p G _ _ hp hG H _ hH
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨n, hn⟩ := IsPGroup.iff_card.1 hG
  obtain ⟨k, -, hk⟩ := (Nat.dvd_prime_pow hp).1 (hn ▸ H.index_dvd_card)
  have key : ∀ g : G, ((MonoidHom.transfer (MonoidHom.id H) g : H) : G) = g ^ (p ^ k) := by
    intro g
    rw [MonoidHom.transfer_eq_pow (MonoidHom.id H) g (fun j g₀ hj => by
      have hj' := hH hj
      rw [← mul_right_inj, ← hj'.comm, mul_inv_cancel_right]), MonoidHom.id_apply]
    show g ^ H.index = g ^ (p ^ k)
    rw [hk]
  refine ⟨k, hk, key, congrArg Set.range (funext key), ?_⟩
  intro hd
  refine MonoidHom.ext fun g => Subtype.ext ?_
  rw [key g, MonoidHom.one_apply, Subgroup.coe_one]
  obtain ⟨c, hc⟩ := hd
  rw [hc, pow_mul, Monoid.pow_exponent_eq_one, one_pow]
