import OMAStatements.S_mo_59328
import Mathlib

theorem Hfst {k A : Type*} [CommRing k] [NonUnitalCommRing A] [Module k A] [IsScalarTower k A A]
    [SMulCommClass k A A] (e : Unitization k A) (he : IsIdempotentElem e) :
    (∀ p : PrimeSpectrum k, PrimeSpectrum.comap (Unitization.fstHom k A).toRingHom p ∉
      (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (Unitization k A)))) ↔ e.fst = 0 := by
  have hmem : ∀ p : PrimeSpectrum k, PrimeSpectrum.comap (Unitization.fstHom k A).toRingHom p ∈
      (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum (Unitization k A))) ↔ e.fst ∉ p.asIdeal := by
    intro p
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen, PrimeSpectrum.comap_asIdeal, Ideal.mem_comap]
    rfl
  simp only [hmem, not_not]
  constructor
  · intro h
    have hn : IsNilpotent e.fst := (nilpotent_iff_mem_prime).mpr fun J hJ => h ⟨J, hJ⟩
    have hi : IsIdempotentElem e.fst := by
      unfold IsIdempotentElem
      rw [← Unitization.fst_mul, he.eq]
    obtain ⟨n, hn⟩ := hn
    rw [← hi.pow_succ_eq n, pow_succ, hn, zero_mul]
  · intro h p
    rw [h]
    exact p.asIdeal.zero_mem

theorem OMA.solution : type_of% @OMA.S_mo_59328.main := by
  intro k A _ _ _ _ _ U
  let Φ := PrimeSpectrum.isIdempotentElemEquivClopens (R := Unitization k A)
  have hidem : ∀ a : A, IsIdempotentElem a → IsIdempotentElem (Unitization.inr a : Unitization k A) := by
    intro a ha
    unfold IsIdempotentElem
    rw [← Unitization.inr_mul, ha.eq]
  constructor
  · rintro ⟨hU, hcond⟩
    let s : TopologicalSpace.Clopens (PrimeSpectrum (Unitization k A)) := ⟨U, hU⟩
    set e := Φ.symm s with he
    have hbo : (PrimeSpectrum.basicOpen (e.1 : Unitization k A) : Set _) = U := by
      have := PrimeSpectrum.basicOpen_isIdempotentElemEquivClopens_symm (R := Unitization k A) s
      rw [he]
      exact congrArg (fun o : TopologicalSpace.Opens (PrimeSpectrum (Unitization k A)) =>
        (o : Set (PrimeSpectrum (Unitization k A)))) this
    have hf : e.1.fst = 0 := (Hfst e.1 e.2).mp (by rw [hbo]; exact hcond)
    have he1 : e.1 = Unitization.inr e.1.snd := by
      ext
      · rw [hf, Unitization.fst_inr]
      · rw [Unitization.snd_inr]
    have ha : IsIdempotentElem e.1.snd := by
      unfold IsIdempotentElem
      apply Unitization.inr_injective (R := k)
      rw [Unitization.inr_mul, ← he1, e.2.eq]
    refine ⟨e.1.snd, ⟨ha, ?_⟩, ?_⟩
    · rw [← hbo, ← he1]
    · rintro a' ⟨ha', hU'⟩
      have hΦ : Φ ⟨_, hidem a' ha'⟩ = Φ ⟨_, hidem _ ha⟩ := by
        apply TopologicalSpace.Clopens.ext
        rw [PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply,
          PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply]
        simp only
        rw [← he1, hbo, hU']
      have := congrArg Subtype.val (Φ.injective hΦ)
      exact Unitization.inr_injective (R := k) this
  · rintro ⟨a, ⟨ha, rfl⟩, -⟩
    refine ⟨?_, ?_⟩
    · have := (Φ ⟨_, hidem a ha⟩).isClopen
      rwa [PrimeSpectrum.coe_isIdempotentElemEquivClopens_apply] at this
    · exact (Hfst _ (hidem a ha)).mpr (Unitization.fst_inr k a)
