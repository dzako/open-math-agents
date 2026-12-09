import OMAStatements.S_mo_404537
import Mathlib

open Matrix in
theorem OMA.solution : type_of% @OMA.S_mo_404537.main := by
  intro n F _ _ hn
  classical
  haveI : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  let P := (powMonoidHom n : Fˣ →* Fˣ).range
  let ψ0 : GL (Fin n) F →* Fˣ ⧸ P := (QuotientGroup.mk' P).comp GeneralLinearGroup.det
  have hcen : Subgroup.center (GL (Fin n) F) ≤ ψ0.ker := by
    intro g hg
    rw [GeneralLinearGroup.center_eq_range_scalar] at hg
    obtain ⟨u, rfl⟩ := hg
    rw [MonoidHom.mem_ker]
    simp only [ψ0, MonoidHom.comp_apply, GeneralLinearGroup.det_scalar, Fintype.card_fin,
      QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
    exact ⟨u, rfl⟩
  let ψ : ProjGenLinGroup (Fin n) F →* Fˣ ⧸ P := QuotientGroup.lift _ ψ0 hcen
  have hψmk : ∀ g, ψ (ProjGenLinGroup.mk g) = ψ0 g := fun g => rfl
  have hsurj : Function.Surjective ψ := by
    intro q
    obtain ⟨u, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨A, hA⟩ := GeneralLinearGroup.det_surjective (n := Fin n) (R := F) u
    exact ⟨ProjGenLinGroup.mk A, by rw [hψmk]; simp [ψ0, hA]⟩
  have hker : (ProjectiveSpecialLinearGroup.toPGL (n := Fin n) (R := F)).range = ψ.ker := by
    ext g
    induction g using Matrix.ProjGenLinGroup.induction_on with | mk g => ?_
    rw [MonoidHom.mem_ker, hψmk, MonoidHom.mem_range]
    constructor
    · rintro ⟨p, hp⟩
      induction p using QuotientGroup.induction_on with | H A => ?_
      rw [ProjectiveSpecialLinearGroup.toPGL_mk, ProjGenLinGroup.mk_eq_mk_iff] at hp
      obtain ⟨u, hu⟩ := hp
      rw [← hu]
      have hA : GeneralLinearGroup.det (SpecialLinearGroup.toGL A) = 1 := by
        ext
        simp [GeneralLinearGroup.val_det_apply]
      simp only [ψ0, MonoidHom.comp_apply, map_mul, GeneralLinearGroup.det_scalar,
        Fintype.card_fin, hA, one_mul, QuotientGroup.mk'_apply, QuotientGroup.eq_one_iff]
      rw [QuotientGroup.mk_one, one_mul, QuotientGroup.eq_one_iff]
      exact ⟨u, rfl⟩
    · intro h
      simp only [ψ0, MonoidHom.comp_apply, QuotientGroup.mk'_apply,
        QuotientGroup.eq_one_iff] at h
      obtain ⟨u, hu⟩ := h
      have hd1 : GeneralLinearGroup.det (g * GeneralLinearGroup.scalar (Fin n) u⁻¹) = 1 := by
        rw [map_mul, GeneralLinearGroup.det_scalar, Fintype.card_fin, ← hu, powMonoidHom_apply,
          inv_pow, mul_inv_cancel]
      have hdet : ((g * GeneralLinearGroup.scalar (Fin n) u⁻¹ : GL (Fin n) F) :
          Matrix (Fin n) (Fin n) F).det = 1 := by
        have := congrArg Units.val hd1
        simpa [GeneralLinearGroup.val_det_apply] using this
      let A : SpecialLinearGroup (Fin n) F := ⟨_, hdet⟩
      refine ⟨QuotientGroup.mk A, ?_⟩
      show ProjGenLinGroup.mk (SpecialLinearGroup.toGL A) = ProjGenLinGroup.mk g
      rw [ProjGenLinGroup.mk_eq_mk_iff]
      refine ⟨u, ?_⟩
      have e : SpecialLinearGroup.toGL A = g * GeneralLinearGroup.scalar (Fin n) u⁻¹ := Units.ext rfl
      rw [e, mul_assoc, ← map_mul, inv_mul_cancel, map_one, mul_one]
  rw [hker, Subgroup.index_ker]
  rw [MonoidHom.range_eq_top.mpr hsurj, Subgroup.card_top]
  have h2 := IsCyclic.index_powMonoidHom_range (G := Fˣ) n
  rw [Subgroup.index] at h2
  rw [h2, Nat.card_eq_fintype_card, Fintype.card_units, Nat.gcd_comm]
