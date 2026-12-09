import OMAStatements.S_mo_342792
import Mathlib

namespace OMA.Aux342792

open OMA.S_mo_342792

lemma general {G H : Type*} [Group G] [Group H] (f : G →* H) (K : Subgroup G) :
    IsOrbitPushforward f K (K.map f) := by
  refine ⟨le_rfl, ?_⟩
  intro Y _ u hu
  have hmk : ∀ k ∈ K, (QuotientGroup.mk k : G ⧸ K) = QuotientGroup.mk 1 := by
    intro k hk
    rw [QuotientGroup.eq]
    simpa using K.inv_mem hk
  have hu1 : ∀ k ∈ K, f k • u (QuotientGroup.mk 1) = u (QuotientGroup.mk 1) := by
    intro k hk
    rw [← hu k (QuotientGroup.mk 1), MulAction.Quotient.smul_mk, smul_eq_mul, mul_one, hmk k hk]
  let v : H ⧸ K.map f → Y := fun x =>
    Quotient.liftOn' x (fun h => h • u (QuotientGroup.mk 1)) (by
      intro a b hab
      have hab' : a⁻¹ * b ∈ K.map f := QuotientGroup.leftRel_apply.mp hab
      obtain ⟨k, hk, hkab⟩ := Subgroup.mem_map.mp hab'
      show a • u (QuotientGroup.mk 1) = b • u (QuotientGroup.mk 1)
      have hb : b = a * f k := by
        rw [hkab]
        group
      rw [hb, mul_smul, hu1 k hk])
  have hv_mk : ∀ h : H, v (QuotientGroup.mk h) = h • u (QuotientGroup.mk 1) := fun h => rfl
  refine ⟨v, ⟨?_, ?_⟩, ?_⟩
  · intro h x
    rcases QuotientGroup.mk_surjective x with ⟨h', rfl⟩
    rw [MulAction.Quotient.smul_mk, hv_mk, hv_mk, smul_eq_mul, mul_smul]
  · intro a
    rw [hv_mk, ← hu a (QuotientGroup.mk 1), MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
  · rintro v' ⟨hv'1, hv'2⟩
    funext x
    rcases QuotientGroup.mk_surjective x with ⟨h, rfl⟩
    rw [hv_mk]
    have h1 : (QuotientGroup.mk h : H ⧸ K.map f) = h • (QuotientGroup.mk 1 : H ⧸ K.map f) := by
      rw [MulAction.Quotient.smul_mk, smul_eq_mul, mul_one]
    rw [h1, hv'1]
    congr 1
    have h2 := hv'2 1
    rw [map_one] at h2
    exact h2

lemma period_map (n k : ℕ) :
    (OMA.S_mo_342792.period n).map (OMA.S_mo_342792.circleMap k) =
      OMA.S_mo_342792.period (k * n) := by
  unfold OMA.S_mo_342792.period OMA.S_mo_342792.circleMap
  rw [MonoidHom.map_zpowers]
  congr 1
  rw [zpowersHom_apply, toAdd_ofAdd, ← ofAdd_zsmul, smul_eq_mul]
  push_cast
  rw [mul_comm]

end OMA.Aux342792

theorem OMA.solution : type_of% @OMA.S_mo_342792.main := by
  refine ⟨fun f K => OMA.Aux342792.general f K, ?_⟩
  intro n k hn hk
  rw [← OMA.Aux342792.period_map]
  exact OMA.Aux342792.general _ _
