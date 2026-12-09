import OMAStatements.S_mo_336621
import Mathlib

open OMA.S_mo_336621

theorem OMA.mo336621_side (x0 y z : ℚ) (hyz : y ≠ z)
    (hs : (y < x0 ∧ z < x0) ∨ (x0 < y ∧ x0 < z)) :
    ((x0 < z ∧ z < y) ∨ (y < z ∧ z < x0)) ∨ ((x0 < y ∧ y < z) ∨ (z < y ∧ y < x0)) := by
  rcases lt_or_gt_of_ne hyz with h | h <;> rcases hs with ⟨a, b⟩ | ⟨a, b⟩
  · exact Or.inl (Or.inr ⟨h, b⟩)
  · exact Or.inr (Or.inl ⟨a, h⟩)
  · exact Or.inr (Or.inr ⟨h, a⟩)
  · exact Or.inl (Or.inl ⟨b, h⟩)

theorem OMA.mo336621_tripod (a b c : ℕ) (ha : 1 ≤ a) (hb : 1 ≤ b) (hc : 1 ≤ c) :
    ¬ HasResolutionFan a b c := by
  rintro ⟨lo, hi, rays, -, -, e, he⟩
  let v0 : vertices a b c := ⟨none, trivial⟩
  let v1 : vertices a b c := ⟨some (0, 0), show 0 < a by omega⟩
  let v2 : vertices a b c := ⟨some (1, 0), show 0 < b by omega⟩
  let v3 : vertices a b c := ⟨some (2, 0), show 0 < c by omega⟩
  have hadj : ∀ v : vertices a b c, (∃ i : Fin 3, v.val = some (i, 0)) →
      v0 ≠ v ∧ ¬ ∃ r ∈ rays, (e v0).val < r ∧ r < (e v).val ∨ (e v).val < r ∧ r < (e v0).val := by
    rintro v ⟨i, hi⟩
    apply (he v0 v).mp
    show adjacent none v.val
    rw [hi]
    rfl
  obtain ⟨h01, n1⟩ := hadj v1 ⟨0, rfl⟩
  obtain ⟨h02, n2⟩ := hadj v2 ⟨1, rfl⟩
  obtain ⟨h03, n3⟩ := hadj v3 ⟨2, rfl⟩
  have hne : ∀ v w : vertices a b c, v ≠ w → (e v).val ≠ (e w).val := fun v w hvw h =>
    hvw (e.injective (Subtype.ext h))
  have d12 : v1 ≠ v2 := fun h => absurd (congrArg Subtype.val h) (show (some ((0 : Fin 3), 0) : Vertex a b c) ≠ some (1, 0) by decide)
  have d13 : v1 ≠ v3 := fun h => absurd (congrArg Subtype.val h) (show (some ((0 : Fin 3), 0) : Vertex a b c) ≠ some (2, 0) by decide)
  have d23 : v2 ≠ v3 := fun h => absurd (congrArg Subtype.val h) (show (some ((1 : Fin 3), 0) : Vertex a b c) ≠ some (2, 0) by decide)
  set x0 := (e v0).val
  set x1 := (e v1).val
  set x2 := (e v2).val
  set x3 := (e v3).val
  have m1 : x1 ∈ rays := (e v1).2
  have m2 : x2 ∈ rays := (e v2).2
  have m3 : x3 ∈ rays := (e v3).2
  have hpair : ∀ y z : ℚ, y ∈ rays → z ∈ rays → y ≠ z →
      (¬ ∃ r ∈ rays, x0 < r ∧ r < y ∨ y < r ∧ r < x0) →
      (¬ ∃ r ∈ rays, x0 < r ∧ r < z ∨ z < r ∧ r < x0) →
      ¬ ((y < x0 ∧ z < x0) ∨ (x0 < y ∧ x0 < z)) := by
    intro y z hy hz hyz ny nz hs
    rcases OMA.mo336621_side x0 y z hyz hs with h | h
    · exact ny ⟨z, hz, h⟩
    · exact nz ⟨y, hy, h⟩
  have p12 := hpair x1 x2 m1 m2 (hne _ _ d12) n1 n2
  have p13 := hpair x1 x3 m1 m3 (hne _ _ d13) n1 n3
  have p23 := hpair x2 x3 m2 m3 (hne _ _ d23) n2 n3
  have s1 := lt_or_gt_of_ne (hne _ _ (Ne.symm h01))
  have s2 := lt_or_gt_of_ne (hne _ _ (Ne.symm h02))
  have s3 := lt_or_gt_of_ne (hne _ _ (Ne.symm h03))
  rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2 <;> rcases s3 with s3 | s3 <;>
    first
    | exact p12 (Or.inl ⟨s1, s2⟩) | exact p12 (Or.inr ⟨s1, s2⟩)
    | exact p13 (Or.inl ⟨s1, s3⟩) | exact p13 (Or.inr ⟨s1, s3⟩)
    | exact p23 (Or.inl ⟨s2, s3⟩) | exact p23 (Or.inr ⟨s2, s3⟩)

theorem OMA.solution : type_of% @OMA.S_mo_336621.main := by
  refine ⟨fun n hn => OMA.mo336621_tripod 1 1 (n - 3) le_rfl le_rfl (by omega), ?_, ?_, ?_⟩ <;>
    exact OMA.mo336621_tripod _ _ _ (by norm_num) (by norm_num) (by norm_num)
