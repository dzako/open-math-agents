import OMAStatements.S_erdos_1155
import Mathlib

/-!
Expose the triangles in random order, padded with three dummy slots per
triangle for integral cut points. Each live triangle has probability
one over the remaining number of slots. A rejected slot changes nothing.
Convexity extrapolates from two interior snapshots to termination.
The expected profile suggested by the tree calculation of Keevash
(arXiv:2610.20414, Section 2) is n^(3/2) / sqrt (8p) at fraction p.
We need just two coarse bounds at p = 1/2 and p = 3/4.
-/

namespace OMA.R_erdos_1155_R1
open OMA.S_erdos_1155 Finset Filter

/-- Exhausting the slots gives the original uniform-deletion recursion. -/
def H1 : Prop := ∀ n : ℕ, ∀ F : ℕ → ℕ → Finset (Sym2 (Fin n)) → ℚ,
    (∀ r E, F 0 r E = E.card) →
    (∀ k r E, F (k+1) (r+1) E =
      (((r:ℚ)+1-(triangles E).card) * F k r E +
        ∑ t ∈ triangles E, F k r (E \ t.sym2)) / ((r:ℚ)+1)) →
    ∀ r : ℕ, (triangles (completeEdges n)).card ≤ r →
      F r r (completeEdges n) = expectedF n

/-- Decreasing expected gains under sampling without replacement. -/
def H2 : Prop := ∀ n : ℕ, ∀ F : ℕ → ℕ → Finset (Sym2 (Fin n)) → ℚ,
    (∀ r E, F 0 r E = E.card) →
    (∀ k r E, F (k+1) (r+1) E =
      (((r:ℚ)+1-(triangles E).card) * F k r E +
        ∑ t ∈ triangles E, F k r (E \ t.sym2)) / ((r:ℚ)+1)) →
    ∀ r : ℕ, ∀ E, (triangles E).card ≤ r →
    ∀ k : ℕ, k < r → F (k+1) r E ≤ F k r E ∧
      (k+1 < r → 2 * F (k+1) r E ≤ F k r E + F (k+2) r E)

/-- Only snapshots strictly before the terminal time. -/
def H3 : Prop := ∀ᶠ n : ℕ in atTop, ∀ F : ℕ → ℕ → Finset (Sym2 (Fin n)) → ℚ,
    (∀ r E, F 0 r E = E.card) →
    (∀ k r E, F (k+1) (r+1) E =
      (((r:ℚ)+1-(triangles E).card) * F k r E +
        ∑ t ∈ triangles E, F k r (E \ t.sym2)) / ((r:ℚ)+1)) →
    let E := completeEdges n
    let m := (triangles E).card
    let s := (n : ℝ)^((3:ℝ)/2)
    (F (2*m) (4*m) E : ℝ) ≤ 3*s/5 ∧ s/3 ≤ (F (3*m) (4*m) E : ℝ)

private theorem extrapolate (m : ℕ) (g : ℕ → ℚ)
    (h : ∀ k : ℕ, k < 4*m → g (k+1) ≤ g k ∧
      (k+1 < 4*m → 2 * g (k+1) ≤ g k + g (k+2))) :
    g (4*m) ≤ g (2*m) ∧ 2 * g (3*m) ≤ g (2*m) + g (4*m) := by
  let d (i : ℕ) := g (i+1) - g i
  have cmp (i j : ℕ) (hij : i ≤ j) (hj : j < 4*m) : d i ≤ d j := by
    induction j, hij using Nat.le_induction with
    | base => exact le_rfl
    | succ j _ ih =>
      apply le_trans (ih (by omega))
      unfold d
      linarith [(h j (by omega)).2 hj]
  have slide (i : ℕ) (hi : i ≤ m) :
      g (3*m+i) ≤ g (3*m) ∧ g (2*m+i) ≤ g (2*m) ∧
      g (2*m+i) - g (2*m) ≤ g (3*m+i) - g (3*m) := by
    induction i with
    | zero => simp
    | succ i ih =>
      obtain ⟨ha,hb,hc⟩ := ih (by omega)
      have hd := cmp (2*m+i) (3*m+i) (by omega) (by omega)
      unfold d at hd
      exact ⟨(h (3*m+i) (by omega)).1.trans ha,(h (2*m+i) (by omega)).1.trans hb,by
        rw [← Nat.add_assoc,← Nat.add_assoc]
        linarith⟩
  have hh := slide m le_rfl
  rw [show 3*m+m = 4*m by omega,show 2*m+m = 3*m by omega] at hh
  exact ⟨hh.1.trans hh.2.1,by linarith [hh.2.2]⟩

theorem main : H1 → H2 → H3 → type_of% @OMA.S_erdos_1155.main := by
  intro terminal shape interior
  refine ⟨1/15,by norm_num,3/5,by norm_num,?_⟩
  filter_upwards [interior] with n hn
  let F : ℕ → ℕ → Finset (Sym2 (Fin n)) → ℚ :=
    Nat.rec (motive := fun _ => ℕ → Finset (Sym2 (Fin n)) → ℚ)
      (fun _ E => E.card) (fun _ f r E =>
        (((r:ℚ)-(triangles E).card) * f (r-1) E +
          ∑ t ∈ triangles E, f (r-1) (E \ t.sym2)) / (r:ℚ))
  have base : ∀ r E, F 0 r E = E.card := fun _ _ => rfl
  have step : (∀ k r E, F (k+1) (r+1) E =
      (((r:ℚ)+1-(triangles E).card) * F k r E +
        ∑ t ∈ triangles E, F k r (E \ t.sym2)) / ((r:ℚ)+1)) := by
    intro k r E
    change (((↑(r+1 : ℕ):ℚ)-(triangles E).card)*F k r E + ∑ t ∈ triangles E, F k r (E \ t.sym2)) / ↑(r+1 : ℕ) = _
    push_cast
    rfl
  let E := completeEdges n
  let m := (triangles E).card
  have hm : (triangles E).card ≤ 4*m := by unfold m; omega
  obtain ⟨hs,ht⟩ := hn F base step
  obtain ⟨up,low⟩ := extrapolate m (fun i => F i (4*m) E) (shape n F base step _ E hm)
  have last : F (4*m) (4*m) E = expectedF n := terminal n F base step _ hm
  rw [last] at up low
  have u : (expectedF n : ℝ) ≤ F (2*m) (4*m) E := by exact_mod_cast up
  have l : 2 * (F (3*m) (4*m) E : ℝ) ≤ F (2*m) (4*m) E + (expectedF n : ℝ) := by
    exact_mod_cast low
  constructor <;> linarith

end OMA.R_erdos_1155_R1
