import OMAStatements.S_mo_292725
import Mathlib
open Polynomial

private lemma rd {R : Type} [CommRing R] [IsDomain R] {p : R[X]} (h : p.coeff 0 ≠ 0) : p.reverse.natDegree = p.natDegree := by
  apply le_antisymm (reverse_natDegree_le p)
  apply le_natDegree_of_ne_zero
  simpa [reverse, coeff_reflect] using h

private lemma ru {R : Type} [CommRing R] [IsDomain R] {p : R[X]} (h : IsUnit p) : IsUnit p.reverse := by
  obtain ⟨r, hr, rfl⟩ := Polynomial.isUnit_iff.mp h
  simpa using (hr.map (C : R →+* R[X]))

private lemma rm {R S : Type} [CommRing R] [IsDomain R] [CommRing S] [IsDomain S] (p : R[X]) (φ : R →+* S) (h : Function.Injective φ) : (p.map φ).reverse = p.reverse.map φ := by
  ext n
  simp [reverse, coeff_reflect, natDegree_map_eq_of_injective h]

private lemma rr {R : Type} [CommRing R] [IsDomain R] {p : R[X]} (h : p.coeff 0 ≠ 0) : p.reverse.reverse = p := by
  unfold reverse
  rw [show (reflect p.natDegree p).natDegree = p.natDegree from rd h]
  exact reflect_reflect

private lemma ri {R : Type} [CommRing R] [IsDomain R] {p : R[X]} (h : p.coeff 0 ≠ 0) (hi : Irreducible p) : Irreducible p.reverse := by
  constructor
  · intro hu
    exact hi.not_isUnit (rr h ▸ ru hu)
  · intro a b hab
    have hp : p ≠ 0 := by rintro rfl; simp at h
    have hn : a.coeff 0 * b.coeff 0 ≠ 0 := by
      rw [← mul_coeff_zero, ← hab, coeff_zero_reverse]; exact leadingCoeff_ne_zero.mpr hp
    have ha := left_ne_zero_of_mul hn
    have hb := right_ne_zero_of_mul hn
    have hn' : a.leadingCoeff * b.leadingCoeff ≠ 0 := by
      apply mul_ne_zero <;> apply leadingCoeff_ne_zero.mpr
      · rintro rfl; simp at ha
      · rintro rfl; simp at hb
    have he := congrArg reverse hab
    rw [rr h, reverse_mul hn'] at he
    rcases hi.isUnit_or_isUnit he with hu | hu
    · exact Or.inl (rr ha ▸ ru hu)
    · exact Or.inr (rr hb ▸ ru hu)

private lemma lcTransfer {R K : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [Field K] [Algebra R K] [IsFractionRing R K] {p : R[X]} (hi : Irreducible p) (hu : IsUnit p.leadingCoeff) : Irreducible (p.map (algebraMap R K)) := by
  obtain ⟨u, hu⟩ := hu
  have hm : (C (↑u⁻¹ : R) * p).Monic := by simp [Monic, leadingCoeff_mul, ← hu]
  have hunit := (u⁻¹).isUnit.map (C : R →+* R[X])
  have hh := hm.irreducible_iff_irreducible_map_fraction_map (K := K) |>.mp ((associated_unit_mul_left _ _ hunit).irreducible_iff.mpr hi)
  rw [Polynomial.map_mul] at hh
  exact (associated_unit_mul_left _ _ (hunit.map (mapRingHom (algebraMap R K)))).irreducible_iff.mp hh
 theorem OMA.solution : type_of% @OMA.S_mo_292725.main := by
  intro R K _ _ _ _ _ _ f a hf ha
  let p := taylorEquiv a f
  have hp : Irreducible p := MulEquiv.irreducible_iff (f := (taylorEquiv a).toMulEquiv) |>.mpr hf
  have hc : IsUnit (p.coeff 0) := by change IsUnit ((taylor a f).coeff 0); simpa using ha
  have hl : p.reverse.leadingCoeff = p.coeff 0 := by rw [← coeff_zero_reverse, rr hc.ne_zero]
  have H := lcTransfer (K := K) (ri hc.ne_zero hp) (hl ▸ hc)
  rw [← rm _ _ (IsFractionRing.injective R K)] at H
  have hn : (p.map (algebraMap R K)).coeff 0 ≠ 0 := by simpa using (hc.map (algebraMap R K)).ne_zero
  have H' := ri (p := (p.map (algebraMap R K)).reverse) (by rw [coeff_zero_reverse]; apply leadingCoeff_ne_zero.mpr; intro e; simp [e] at hn) H
  rw [rr hn] at H'
  apply (MulEquiv.irreducible_iff (f := (taylorEquiv (algebraMap R K a)).toMulEquiv)).mp
  change Irreducible (taylor (algebraMap R K a) (f.map _))
  change Irreducible ((taylor a f).map _) at H'
  simpa [taylor_apply, map_comp] using H'

private lemma rl {R : Type} [CommRing R] [IsDomain R] (p : R[X]) (h : p.coeff 0 ≠ 0) : p.reverse.leadingCoeff = p.coeff 0 := by
  rw [← coeff_zero_reverse, rr h]
