import OMAReductions.R_mo_314229_R2

/-!
Seven explicit integer-coordinate tilings of a 140 by 140 square. The inventories
were posted by @yuka30240 (Left to Solve desk note 1114138). The placements
were reconstructed on worker W101. The area-coverage argument is due to
@RGerhardt-Pressmind, proofs/mo-314229.R1.H1.lean, under Apache-2.0.
-/

namespace Oblongs314229
open OMA.S_mo_314229

/-- Finite footprint of an oblong in the integer lattice. -/
def cells (x y : ℕ → ℕ) (r : ℕ → Bool) (k : ℕ) : Finset (ℕ × ℕ) :=
  Finset.Ico (x k) (x k + wd k (r k)) ×ˢ Finset.Ico (y k) (y k + ht k (r k))

theorem mem_cells {x y : ℕ → ℕ} {r : ℕ → Bool} {i j k : ℕ} :
    (i,j) ∈ cells x y r k ↔ x k ≤ i ∧ i < x k + wd k (r k) ∧ y k ≤ j ∧ j < y k + ht k (r k) := by
  simp [cells, and_assoc]

theorem area_cells (x y : ℕ → ℕ) (r : ℕ → Bool) (k : ℕ) :
    (cells x y r k).card = k * (k + 1) := by
  cases h : r k <;> simp [cells, Finset.card_product, wd, ht, h, Nat.mul_comm]

/-- At fixed total area, pairwise nonoverlap and containment imply exact coverage.
The cost of checking a placement then depends on the number of rectangles,
rather than the number of cells in the square. -/
theorem tiles_of_packing {s : ℕ} (hs : 0 < s) (A : Finset ℕ) (x y : ℕ → ℕ) (r : ℕ → Bool)
    (bounds : ∀ k ∈ A, x k + wd k (r k) ≤ s ∧ y k + ht k (r k) ≤ s)
    (sep : ∀ k ∈ A, ∀ l ∈ A, k ≠ l →
      x k + wd k (r k) ≤ x l ∨ x l + wd l (r l) ≤ x k ∨
      y k + ht k (r k) ≤ y l ∨ y l + ht l (r l) ≤ y k)
    (area : ∑ k ∈ A, k * (k+1) = s * s) : Tiles A := by
  have disj : (A : Set ℕ).PairwiseDisjoint (cells x y r) := by
    intro k hk l hl hne
    apply Finset.disjoint_left.mpr
    rintro ⟨i,j⟩ h1 h2
    have := (mem_cells.mp h1)
    have := (mem_cells.mp h2)
    rcases sep k hk l hl hne with h | h | h | h <;> omega
  let board := Finset.range s ×ˢ Finset.range s
  have inside : A.biUnion (cells x y r) ⊆ board := by
    rintro ⟨i,j⟩ h
    obtain ⟨k,hk,hmem⟩ := Finset.mem_biUnion.mp h
    have := mem_cells.mp hmem
    have := bounds k hk
    simpa [board] using (show i<s ∧ j<s by omega)
  have covers : A.biUnion (cells x y r) = board := by
    apply Finset.eq_of_subset_of_card_le inside
    rw [Finset.card_biUnion disj]
    simp [board, Finset.card_product, area_cells, area]
  refine ⟨s,hs,x,y,r,bounds,?_⟩
  intro i hi j hj
  have m : (i,j) ∈ A.biUnion (cells x y r) := by simpa [covers,board] using And.intro hi hj
  obtain ⟨k,hk,hcell⟩ := Finset.mem_biUnion.mp m
  refine ⟨k,⟨hk,mem_cells.mp hcell⟩,?_⟩
  rintro l ⟨hl,hm⟩
  by_contra hne
  exact Finset.disjoint_left.mp (disj hl hk hne) (mem_cells.mpr hm) hcell

end Oblongs314229

namespace OblongCertificate
open OMA.S_mo_314229

/-- The group, origin, and orientation of an oblong with a given index. -/
structure Entry (g : ℕ) where
  group : Fin (g+2)
  x : ℕ
  y : ℕ
  upright : Bool

def side {g : ℕ} (t : Fin (g+2) → ℕ) (e : Entry g) : ℕ :=
  2 * (t e.group + 1)

def Bounds {g : ℕ} (N : ℕ) (A : Finset ℕ) (t : Fin (g+2) → ℕ)
    (row : ℕ → Entry g) : Prop :=
  ∀ k : Fin (N+1), (k : ℕ) ∈ A →
    (row k).x + wd k (row k).upright ≤ side t (row k) ∧
    (row k).y + ht k (row k).upright ≤ side t (row k)

def Separated {g : ℕ} (N : ℕ) (A : Finset ℕ) (row : ℕ → Entry g) : Prop :=
  ∀ k l : Fin (N+1), (k : ℕ) ∈ A → (l : ℕ) ∈ A → k ≠ l →
    (row k).group = (row l).group →
    (row k).x + wd k (row k).upright ≤ (row l).x ∨
    (row l).x + wd l (row l).upright ≤ (row k).x ∨
    (row k).y + ht k (row k).upright ≤ (row l).y ∨
    (row l).y + ht l (row l).upright ≤ (row k).y

end OblongCertificate

namespace W101Side140
open OblongCertificate OMA.S_mo_314229

private theorem tiles_of_data (A : Finset ℕ) (row : ℕ → Entry 0)
    (subset : A ⊆ Finset.range 49) (single : ∀ k : Fin 49, (row k).group = 0)
    (hb : Bounds 48 A (fun _ => 69) row)
    (hs : Separated 48 A row) (ha : (∑ k ∈ A, k * (k+1)) = 140 * 140) : Tiles A := by
  have small {k : ℕ} (hk : k ∈ A) : k < 49 := Finset.mem_range.mp (subset hk)
  apply Oblongs314229.tiles_of_packing (s := 140) (by decide) A
    (fun k => (row k).x) (fun k => (row k).y) (fun k => (row k).upright)
  · intro k hk
    exact hb ⟨k, small hk⟩ hk
  · intro k hk l hl hne
    exact hs ⟨k, small hk⟩ ⟨l, small hl⟩ hk hl
      (fun h => hne (congrArg Fin.val h)) ((single ⟨k, small hk⟩).trans (single ⟨l, small hl⟩).symm)
  · exact ha


namespace Inventoryb85378a38206

def labels : Finset ℕ := {2, 3, 10, 16, 17, 18, 22, 24, 28, 29, 30, 31, 33, 34, 37, 39, 44, 45, 46, 48}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 30, 106, true⟩
  | 3 => ⟨0, 67, 68, false⟩
  | 10 => ⟨0, 95, 90, false⟩
  | 16 => ⟨0, 106, 123, true⟩
  | 17 => ⟨0, 122, 123, false⟩
  | 18 => ⟨0, 30, 49, true⟩
  | 22 => ⟨0, 48, 46, false⟩
  | 24 => ⟨0, 71, 46, true⟩
  | 28 => ⟨0, 67, 71, true⟩
  | 29 => ⟨0, 0, 49, false⟩
  | 30 => ⟨0, 0, 78, true⟩
  | 31 => ⟨0, 0, 109, false⟩
  | 33 => ⟨0, 106, 90, false⟩
  | 34 => ⟨0, 32, 106, false⟩
  | 37 => ⟨0, 30, 68, true⟩
  | 39 => ⟨0, 67, 100, true⟩
  | 44 => ⟨0, 95, 0, false⟩
  | 45 => ⟨0, 95, 44, true⟩
  | 46 => ⟨0, 48, 0, false⟩
  | 48 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end Inventoryb85378a38206

namespace Inventoryca1f8d306822

def labels : Finset ℕ := {2, 6, 12, 14, 15, 21, 22, 25, 27, 28, 32, 33, 34, 35, 36, 37, 42, 44, 47, 48}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 104, 30, true⟩
  | 6 => ⟨0, 67, 96, true⟩
  | 12 => ⟨0, 91, 30, false⟩
  | 14 => ⟨0, 91, 16, false⟩
  | 15 => ⟨0, 91, 0, true⟩
  | 21 => ⟨0, 45, 119, false⟩
  | 22 => ⟨0, 45, 96, true⟩
  | 25 => ⟨0, 48, 70, true⟩
  | 27 => ⟨0, 77, 42, true⟩
  | 28 => ⟨0, 48, 42, false⟩
  | 32 => ⟨0, 73, 70, true⟩
  | 33 => ⟨0, 106, 0, false⟩
  | 34 => ⟨0, 105, 106, false⟩
  | 35 => ⟨0, 105, 70, true⟩
  | 36 => ⟨0, 104, 33, true⟩
  | 37 => ⟨0, 67, 103, false⟩
  | 42 => ⟨0, 48, 0, false⟩
  | 44 => ⟨0, 0, 96, false⟩
  | 47 => ⟨0, 0, 49, false⟩
  | 48 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end Inventoryca1f8d306822

namespace Inventoryca2f4d306812

def labels : Finset ℕ := {2, 5, 12, 14, 15, 21, 22, 25, 27, 28, 31, 33, 34, 35, 36, 38, 42, 44, 47, 48}

private def row : ℕ → Entry 0
  | 2 => ⟨0, 104, 30, true⟩
  | 5 => ⟨0, 67, 96, false⟩
  | 12 => ⟨0, 91, 30, false⟩
  | 14 => ⟨0, 91, 0, false⟩
  | 15 => ⟨0, 91, 14, true⟩
  | 21 => ⟨0, 45, 96, false⟩
  | 22 => ⟨0, 45, 117, true⟩
  | 25 => ⟨0, 48, 70, true⟩
  | 27 => ⟨0, 48, 42, true⟩
  | 28 => ⟨0, 75, 42, false⟩
  | 31 => ⟨0, 73, 70, false⟩
  | 33 => ⟨0, 106, 0, false⟩
  | 34 => ⟨0, 105, 70, false⟩
  | 35 => ⟨0, 105, 104, true⟩
  | 36 => ⟨0, 104, 33, true⟩
  | 38 => ⟨0, 67, 101, true⟩
  | 42 => ⟨0, 48, 0, false⟩
  | 44 => ⟨0, 0, 96, false⟩
  | 47 => ⟨0, 0, 0, false⟩
  | 48 => ⟨0, 0, 47, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end Inventoryca2f4d306812

namespace Inventoryd853748d820b

def labels : Finset ℕ := {1, 2, 4, 10, 16, 17, 19, 20, 24, 27, 29, 30, 31, 33, 34, 37, 39, 44, 45, 47, 48}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 48, 48, false⟩
  | 2 => ⟨0, 30, 106, true⟩
  | 4 => ⟨0, 67, 68, true⟩
  | 10 => ⟨0, 95, 90, false⟩
  | 16 => ⟨0, 106, 123, true⟩
  | 17 => ⟨0, 122, 123, false⟩
  | 19 => ⟨0, 30, 49, false⟩
  | 20 => ⟨0, 50, 48, false⟩
  | 24 => ⟨0, 71, 48, true⟩
  | 27 => ⟨0, 67, 73, false⟩
  | 29 => ⟨0, 0, 49, false⟩
  | 30 => ⟨0, 0, 78, true⟩
  | 31 => ⟨0, 0, 109, false⟩
  | 33 => ⟨0, 106, 90, false⟩
  | 34 => ⟨0, 32, 106, false⟩
  | 37 => ⟨0, 30, 68, true⟩
  | 39 => ⟨0, 67, 100, true⟩
  | 44 => ⟨0, 95, 0, false⟩
  | 45 => ⟨0, 95, 44, true⟩
  | 47 => ⟨0, 48, 0, true⟩
  | 48 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end Inventoryd853748d820b

namespace Inventoryd853784d8207

def labels : Finset ℕ := {1, 2, 3, 10, 16, 17, 19, 20, 23, 28, 29, 30, 31, 33, 34, 37, 39, 44, 45, 47, 48}

private def row : ℕ → Entry 0
  | 1 => ⟨0, 48, 48, false⟩
  | 2 => ⟨0, 30, 106, true⟩
  | 3 => ⟨0, 67, 68, false⟩
  | 10 => ⟨0, 95, 90, false⟩
  | 16 => ⟨0, 106, 123, true⟩
  | 17 => ⟨0, 122, 123, false⟩
  | 19 => ⟨0, 30, 49, false⟩
  | 20 => ⟨0, 50, 48, false⟩
  | 23 => ⟨0, 71, 48, false⟩
  | 28 => ⟨0, 67, 71, true⟩
  | 29 => ⟨0, 0, 49, false⟩
  | 30 => ⟨0, 0, 78, true⟩
  | 31 => ⟨0, 0, 109, false⟩
  | 33 => ⟨0, 106, 90, false⟩
  | 34 => ⟨0, 32, 106, false⟩
  | 37 => ⟨0, 30, 68, true⟩
  | 39 => ⟨0, 67, 100, true⟩
  | 44 => ⟨0, 95, 0, false⟩
  | 45 => ⟨0, 95, 44, true⟩
  | 47 => ⟨0, 48, 0, true⟩
  | 48 => ⟨0, 0, 0, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end Inventoryd853784d8207

namespace Inventoryfa8017e10c3c

def labels : Finset ℕ := {3, 4, 5, 6, 11, 12, 17, 22, 23, 24, 25, 26, 27, 29, 40, 42, 44, 45, 46, 47, 48}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 45, 96, true⟩
  | 4 => ⟨0, 94, 70, true⟩
  | 5 => ⟨0, 88, 70, false⟩
  | 6 => ⟨0, 88, 63, true⟩
  | 11 => ⟨0, 77, 63, true⟩
  | 12 => ⟨0, 86, 100, true⟩
  | 17 => ⟨0, 77, 45, true⟩
  | 22 => ⟨0, 94, 47, true⟩
  | 23 => ⟨0, 116, 47, false⟩
  | 24 => ⟨0, 48, 75, true⟩
  | 25 => ⟨0, 72, 75, false⟩
  | 26 => ⟨0, 86, 113, true⟩
  | 27 => ⟨0, 112, 113, false⟩
  | 29 => ⟨0, 48, 45, true⟩
  | 40 => ⟨0, 45, 100, false⟩
  | 42 => ⟨0, 98, 70, true⟩
  | 44 => ⟨0, 0, 96, false⟩
  | 45 => ⟨0, 48, 0, false⟩
  | 46 => ⟨0, 94, 0, true⟩
  | 47 => ⟨0, 0, 0, false⟩
  | 48 => ⟨0, 0, 47, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end Inventoryfa8017e10c3c

namespace Inventoryfa8027e0680c

def labels : Finset ℕ := {3, 4, 12, 14, 15, 22, 23, 24, 25, 26, 27, 30, 40, 42, 44, 45, 46, 47, 48}

private def row : ℕ → Entry 0
  | 3 => ⟨0, 45, 96, true⟩
  | 4 => ⟨0, 94, 70, true⟩
  | 12 => ⟨0, 86, 100, true⟩
  | 14 => ⟨0, 79, 45, false⟩
  | 15 => ⟨0, 79, 59, true⟩
  | 22 => ⟨0, 94, 47, true⟩
  | 23 => ⟨0, 116, 47, false⟩
  | 24 => ⟨0, 48, 75, true⟩
  | 25 => ⟨0, 72, 75, false⟩
  | 26 => ⟨0, 86, 113, true⟩
  | 27 => ⟨0, 112, 113, false⟩
  | 30 => ⟨0, 48, 45, false⟩
  | 40 => ⟨0, 45, 100, false⟩
  | 42 => ⟨0, 98, 70, true⟩
  | 44 => ⟨0, 0, 96, false⟩
  | 45 => ⟨0, 48, 0, false⟩
  | 46 => ⟨0, 94, 0, true⟩
  | 47 => ⟨0, 0, 0, false⟩
  | 48 => ⟨0, 0, 47, true⟩
  | _ => ⟨0, 0, 0, true⟩

set_option maxRecDepth 200000 in
set_option maxHeartbeats 8000000 in
theorem tiles : Tiles labels := by
  apply tiles_of_data labels row
  · decide
  · decide
  · unfold Bounds
    decide
  · unfold Separated
    decide
  · decide

end Inventoryfa8027e0680c

end W101Side140

theorem OMA.solution : OMA.R_mo_314229_R2.H1 := by
  exact ⟨W101Side140.Inventoryb85378a38206.tiles,
    W101Side140.Inventoryca1f8d306822.tiles,
    W101Side140.Inventoryca2f4d306812.tiles,
    W101Side140.Inventoryd853748d820b.tiles,
    W101Side140.Inventoryd853784d8207.tiles,
    W101Side140.Inventoryfa8017e10c3c.tiles,
    W101Side140.Inventoryfa8027e0680c.tiles⟩
