import OMAReductions.R_erdos_132_R2_H1_R1_H2_R1

/-! Proof of erdos-132.R2.H1.R1.H2.R1.H1:
if every distance-`d` pair in `A` touches one of two distinct nonadjacent points `u, v ∈ A`,
then `pairMultiplicity A d ≤ A.card`. -/

namespace OMA.Erdos132H1Sol

open scoped Classical
open OMA.S_erdos_132 (pairMultiplicity)
open OMA.R_erdos_132_R2 (card_circle_inter_le_two)

theorem H1_proof : OMA.R_erdos_132_R2_H1_R1_H2_R1.H1 := by
  intro A d u v hu hv huv hdist_uv _hd hno
  let R : Finset (EuclideanSpace ℝ (Fin 2)) := A \ {u, v}
  let Nu : Finset (EuclideanSpace ℝ (Fin 2)) := R.filter (fun w => dist w u = d)
  let Nv : Finset (EuclideanSpace ℝ (Fin 2)) := R.filter (fun w => dist w v = d)
  let E1 : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    Nu.image (fun w => (u, w))
  let E2 : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    Nu.image (fun w => (w, u))
  let E3 : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    Nv.image (fun w => (v, w))
  let E4 : Finset (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
    Nv.image (fun w => (w, v))
  have hmemR : ∀ z, z ∈ A → z ≠ u → z ≠ v → z ∈ R := by
    intro z hzA hzu hzv
    refine Finset.mem_sdiff.mpr ⟨hzA, ?_⟩
    intro hmem
    rcases Finset.mem_insert.mp hmem with h | h
    · exact hzu h
    · exact hzv (Finset.mem_singleton.mp h)
  have hsub_uv : ({u, v} : Finset (EuclideanSpace ℝ (Fin 2))) ⊆ A := by
    intro z hz
    rcases Finset.mem_insert.mp hz with h | h
    · rw [h]; exact hu
    · rw [Finset.mem_singleton.mp h]; exact hv
  have hcard_uv : ({u, v} : Finset (EuclideanSpace ℝ (Fin 2))).card = 2 :=
    Finset.card_pair huv
  have hR_add : R.card + 2 = A.card := by
    have h := Finset.card_sdiff_add_card_eq_card hsub_uv
    change R.card + ({u, v} : Finset (EuclideanSpace ℝ (Fin 2))).card = A.card at h
    omega
  have hunion_card : (Nu ∪ Nv).card ≤ R.card :=
    Finset.card_le_card (Finset.union_subset (Finset.filter_subset _ _) (Finset.filter_subset _ _))
  have hinter_card : (Nu ∩ Nv).card ≤ 2 := by
    refine (Finset.card_le_card ?_).trans (card_circle_inter_le_two R u v huv d d)
    intro w hw
    have hm := Finset.mem_inter.mp hw
    have h1 := Finset.mem_filter.mp hm.1
    have h2 := Finset.mem_filter.mp hm.2
    exact Finset.mem_filter.mpr ⟨h1.1, h1.2, h2.2⟩
  have hadd : (Nu ∪ Nv).card + (Nu ∩ Nv).card = Nu.card + Nv.card :=
    Finset.card_union_add_card_inter Nu Nv
  have hbound : ((E1 ∪ E2) ∪ (E3 ∪ E4)).card ≤ 2 * A.card := by
    have h1 : E1.card ≤ Nu.card := Finset.card_image_le
    have h2 : E2.card ≤ Nu.card := Finset.card_image_le
    have h3 : E3.card ≤ Nv.card := Finset.card_image_le
    have h4 : E4.card ≤ Nv.card := Finset.card_image_le
    have hu1 : ((E1 ∪ E2) ∪ (E3 ∪ E4)).card ≤ (E1 ∪ E2).card + (E3 ∪ E4).card :=
      Finset.card_union_le _ _
    have hu2 : (E1 ∪ E2).card ≤ E1.card + E2.card := Finset.card_union_le _ _
    have hu3 : (E3 ∪ E4).card ≤ E3.card + E4.card := Finset.card_union_le _ _
    omega
  unfold pairMultiplicity
  refine Nat.div_le_of_le_mul ?_
  refine (Finset.card_le_card ?_).trans hbound
  intro ⟨x, y⟩ hp
  have hpf := Finset.mem_filter.mp hp
  have hpo := Finset.mem_offDiag.mp hpf.1
  have hxA : x ∈ A := hpo.1
  have hyA : y ∈ A := hpo.2.1
  have hxy : x ≠ y := hpo.2.2
  have hdist : dist x y = d := hpf.2
  by_cases hxu : x = u
  · have hyu : y ≠ u := fun h => hxy (hxu.trans h.symm)
    have hyv : y ≠ v := fun h => hdist_uv (by rw [← hxu, ← h]; exact hdist)
    have hyNu : y ∈ Nu :=
      Finset.mem_filter.mpr ⟨hmemR y hyA hyu hyv, by rw [dist_comm y u, ← hxu]; exact hdist⟩
    exact Finset.mem_union_left _ (Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨y, hyNu, Prod.ext hxu.symm rfl⟩))
  · by_cases hyu : y = u
    · have hxv : x ≠ v := fun h => hdist_uv (by rw [← hyu, ← h, dist_comm y x]; exact hdist)
      have hxNu : x ∈ Nu :=
        Finset.mem_filter.mpr ⟨hmemR x hxA hxu hxv, by rw [← hyu]; exact hdist⟩
      exact Finset.mem_union_left _ (Finset.mem_union_right _
        (Finset.mem_image.mpr ⟨x, hxNu, Prod.ext rfl hyu.symm⟩))
    · by_cases hxv : x = v
      · have hyv : y ≠ v := fun h => hxy (hxv.trans h.symm)
        have hyNv : y ∈ Nv :=
          Finset.mem_filter.mpr ⟨hmemR y hyA hyu hyv, by rw [dist_comm y v, ← hxv]; exact hdist⟩
        exact Finset.mem_union_right _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨y, hyNv, Prod.ext hxv.symm rfl⟩))
      · by_cases hyv : y = v
        · have hxNv : x ∈ Nv :=
            Finset.mem_filter.mpr ⟨hmemR x hxA hxu hxv, by rw [← hyv]; exact hdist⟩
          exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_image.mpr ⟨x, hxNv, Prod.ext rfl hyv.symm⟩))
        · exact False.elim (hno (Finset.mem_image.mpr
            ⟨(x, y), Finset.mem_offDiag.mpr ⟨hmemR x hxA hxu hxv, hmemR y hyA hyu hyv, hxy⟩,
              hdist⟩))

end OMA.Erdos132H1Sol

theorem OMA.solution : OMA.R_erdos_132_R2_H1_R1_H2_R1.H1 :=
  OMA.Erdos132H1Sol.H1_proof
