import OMAStatements.S_arxiv_2307_00416
import Mathlib

open OMA.S_arxiv_2307_00416

lemma P2307_spec {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) :
    I.radical ^ thickness I ≤ I := by
  classical
  unfold thickness
  convert Nat.find_spec (I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing)

lemma P2307_min {R : Type*} [CommRing R] [IsNoetherianRing R] (I : Ideal R) (n : ℕ)
    (h : I.radical ^ n ≤ I) : thickness I ≤ n := by
  classical
  unfold thickness
  convert Nat.find_min' (I.exists_radical_pow_le_of_fg I.radical.fg_of_isNoetherianRing) h

lemma P2307_loc {R : Type*} [CommRing R] (I : Ideal R) (P : Ideal R) [P.IsPrime] (n : ℕ) :
    (I.radical ^ n).map (algebraMap R (Localization.AtPrime P)) =
      (I.map (algebraMap R (Localization.AtPrime P))).radical ^ n := by
  rw [Ideal.map_pow, IsLocalization.map_radical P.primeCompl]

theorem OMA.solution : type_of% @OMA.S_arxiv_2307_00416.main := by
  intro R _ _ I
  have hloc : ∀ P : {P : Ideal R // P.IsMaximal}, localThickness I P ≤ thickness I := by
    intro P
    haveI : P.val.IsPrime := P.property.isPrime
    unfold localThickness
    apply P2307_min
    rw [← P2307_loc]
    exact Ideal.map_mono (P2307_spec I)
  have hbdd : BddAbove (Set.range (localThickness I)) := ⟨thickness I, by
    rintro _ ⟨P, rfl⟩; exact hloc P⟩
  apply le_antisymm
  · apply P2307_min
    apply Ideal.le_of_localization_maximal
    intro P hP
    haveI : P.IsPrime := hP.isPrime
    rw [P2307_loc]
    have h1 : localThickness I ⟨P, hP⟩ ≤ ⨆ Q, localThickness I Q := le_ciSup hbdd ⟨P, hP⟩
    have h2 := P2307_spec (I.map (algebraMap R (Localization.AtPrime P)))
    refine le_trans (Ideal.pow_le_pow_right ?_) h2
    exact h1
  · exact ciSup_le' hloc
