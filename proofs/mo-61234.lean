import OMAStatements.S_mo_61234
import Mathlib

namespace OMA.P_mo_61234

open OMA.S_mo_61234

private abbrev settings (i : Fin 2) : ℕ := if i = 0 then 2 else 1
private abbrev outcomes : Fin 2 → ℕ := fun _ => 2

private def flipOutputs (r : Fin 2 → Fin 2) (i : Fin 2) : Fin 2 :=
  if i = 0 ∧ r 1 = 1 then Fin.rev (r i) else r i

private theorem flipOutputs_one (r : Fin 2 → Fin 2) : flipOutputs r 1 = r 1 := by
  simp [flipOutputs]

private theorem flipOutputs_twice (r : Fin 2 → Fin 2) : flipOutputs (flipOutputs r) = r := by
  funext i
  change (if i = 0 ∧ flipOutputs r 1 = 1 then Fin.rev (flipOutputs r i) else flipOutputs r i) = r i
  rw [flipOutputs_one]
  by_cases h : i = 0 ∧ r 1 = 1
  · simp [flipOutputs, h]
  · simp [flipOutputs, h]

private def flipStrategy (v : Strategy settings outcomes) : Strategy settings outcomes :=
  fun i s => if i = 0 ∧ v 1 0 = 1 then Fin.rev (v i s) else v i s

private def transform : Behavior settings outcomes ≃ₗ[ℝ] Behavior settings outcomes where
  toFun p s r := p s (flipOutputs r)
  invFun p s r := p s (flipOutputs r)
  left_inv p := funext fun s => funext fun r => congrArg (p s) (flipOutputs_twice r)
  right_inv p := funext fun s => funext fun r => congrArg (p s) (flipOutputs_twice r)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

private theorem transform_vertex (v : Strategy settings outcomes) :
    transform (vertex v) = vertex (flipStrategy v) := by
  funext s r
  change vertex v s (flipOutputs r) = vertex (flipStrategy v) s r
  have hs : flipOutputs (fun i => v i (s i)) = fun i => flipStrategy v i (s i) := by
    have hb : s 1 = (0 : Fin (settings 1)) := by
      apply Fin.ext
      have hlt : (s 1).val < 1 := (s 1).isLt
      change (s 1).val = 0
      omega
    funext i
    simp only [flipOutputs, flipStrategy]
    rw [hb]
  have he : flipOutputs r = (fun i => v i (s i)) ↔ r = (fun i => flipStrategy v i (s i)) := by
    rw [← hs]
    constructor
    · intro h
      simpa only [flipOutputs_twice] using congrArg flipOutputs h
    · intro h
      simpa only [flipOutputs_twice] using congrArg flipOutputs h
  simp only [vertex, he]

private theorem transform_twice (p : Behavior settings outcomes) : transform (transform p) = p :=
  transform.left_inv p

private theorem transform_bell : transform '' bell settings outcomes = bell settings outcomes := by
  let vertices := Set.range (vertex (m := settings) (o := outcomes))
  change transform.toLinearMap '' convexHull ℝ vertices = convexHull ℝ vertices
  rw [transform.toLinearMap.image_convexHull]
  congr 1
  apply Set.Subset.antisymm
  · rintro _ ⟨_, ⟨v, rfl⟩, rfl⟩
    exact ⟨flipStrategy v, (transform_vertex v).symm⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨transform (vertex v), ⟨flipStrategy v, (transform_vertex v).symm⟩, ?_⟩
    exact transform_twice (vertex v)

private theorem transform_image_face {A F : Set (Behavior settings outcomes)}
    (h : Convex ℝ F ∧ IsExtreme ℝ A F) :
    Convex ℝ (transform '' F) ∧ IsExtreme ℝ (transform '' A) (transform '' F) := by
  refine ⟨h.1.linear_image transform.toLinearMap, ⟨Set.image_mono h.2.subset, ?_⟩⟩
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩ hseg
  have himage : transform '' openSegment ℝ x y = openSegment ℝ (transform x) (transform y) :=
    image_openSegment ℝ transform.toLinearMap.toAffineMap x y
  rw [← himage] at hseg
  obtain ⟨w, hw, hwz⟩ := hseg
  rw [transform.injective hwz] at hw
  exact ⟨x, h.2.left_mem_of_mem_openSegment hx hy hz hw, rfl⟩

private theorem transform_faces (F : Set (Behavior settings outcomes)) :
    (Convex ℝ F ∧ IsExtreme ℝ (bell settings outcomes) F) ↔
      (Convex ℝ (transform '' F) ∧ IsExtreme ℝ (bell settings outcomes) (transform '' F)) := by
  constructor
  · intro h
    simpa only [transform_bell] using transform_image_face h
  · intro h
    have himage : transform '' (transform '' F) = F := by
      rw [Set.image_image]
      change (fun x => transform (transform x)) '' F = F
      simp [transform_twice]
    simpa only [transform_bell, himage] using transform_image_face h

private theorem vertex_outputs {v w : Strategy settings outcomes} (h : vertex v = vertex w)
    (s : (i : Fin 2) → Fin (settings i)) : (fun i => v i (s i)) = fun i => w i (s i) := by
  classical
  by_contra hne
  have hvalue := congrFun (congrFun h s) (fun i => v i (s i))
  simp [vertex, hne] at hvalue

private def zeroStrategy : Strategy settings outcomes := fun _ _ => 0
private def bobOne : Strategy settings outcomes := fun i _ => i

private theorem flip_bobOne (i : Fin 2) (s : Fin (settings i)) : flipStrategy bobOne i s = 1 := by
  fin_cases i
  · change Fin.rev (0 : Fin 2) = 1
    decide
  · rfl

private theorem transform_not_relabeling (L : Relabeling settings outcomes) :
    ∃ v : Strategy settings outcomes, transform (vertex v) ≠ vertex (L.act v) := by
  by_cases h0 : transform (vertex zeroStrategy) = vertex (L.act zeroStrategy)
  · refine ⟨bobOne, ?_⟩
    intro h1
    let s : (i : Fin 2) → Fin (settings i) := fun i => ⟨0, by fin_cases i <;> decide⟩
    let i := L.party.symm 0
    have hi : L.party i = 0 := L.party.apply_symm_apply 0
    have hl : L.act zeroStrategy i (s i) = L.act bobOne i (s i) := by
      exact congrArg ((L.output i (s i)).symm) hi.symm
    have h0' := congrFun (vertex_outputs ((transform_vertex zeroStrategy).symm.trans h0) s) i
    have h1' := congrFun (vertex_outputs ((transform_vertex bobOne).symm.trans h1) s) i
    have hz : flipStrategy zeroStrategy i (s i) = 0 := by simp [flipStrategy, zeroStrategy]
    exact (zero_ne_one : (0 : Fin 2) ≠ 1)
      (hz.symm.trans (h0'.trans (hl.trans (h1'.symm.trans (flip_bobOne i (s i))))))
  · exact ⟨zeroStrategy, h0⟩

end OMA.P_mo_61234

open OMA.P_mo_61234

theorem OMA.solution : type_of% @OMA.S_mo_61234.main := by
  refine ⟨2, settings, outcomes, by decide, ?_, transform.toEquiv, ?_, ?_, ?_⟩
  · intro i
    fin_cases i <;> decide
  · exact transform_bell
  · exact transform_faces
  · exact transform_not_relabeling
