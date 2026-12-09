import OMAStatements.S_mo_372385
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_372385.main := by
  intro R _ I J
  have hs : Function.Surjective (Ideal.Quotient.mk I) := Ideal.Quotient.mk_surjective
  have hker : RingHom.ker (Ideal.Quotient.mk I) = I := Ideal.mk_ker
  have hle : RingHom.ker (Ideal.Quotient.mk I) ≤ I ⊔ J := by
    rw [hker]; exact le_sup_left
  have hcomap : (J.map (Ideal.Quotient.mk I)).comap (Ideal.Quotient.mk I) = I ⊔ J := by
    rw [Ideal.comap_map_of_surjective _ hs, ← RingHom.ker_eq_comap_bot, hker, sup_comm]
  have hmap : (I ⊔ J).map (Ideal.Quotient.mk I) = J.map (Ideal.Quotient.mk I) := by
    rw [Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]
  refine ⟨⟨fun h => ?_, fun h => ?_⟩, ⟨fun h => ?_, fun h => ?_⟩⟩
  · rw [← hmap]; exact Ideal.map_isPrime_of_surjective hs hle
  · rw [← hcomap]; exact Ideal.comap_isPrime _ _
  · rw [← hmap, ← Ideal.radical_eq_iff, ← Ideal.map_radical_of_surjective hs hle,
      Ideal.radical_eq_iff.mpr h]
  · rw [← hcomap]; exact h.comap _
