import OMAStatements.S_mo_282373
import Mathlib

/-!
Every tower a n is transitive (ordinals are transitive, powersets of transitive
sets are transitive), hence increasing in n; it is also monotone in a. The
backward direction: every tower is in G (ord, then power), and G is closed
under subsets. The forward direction is an induction on G: pairs go one level
above a common bound, unions stay inside a transitive tower, subsets are
immediate, and powersets go one level up.
-/

theorem OMA.solution : type_of% @OMA.S_mo_282373.main := by
  have htr : ∀ (a : Ordinal) (n : ℕ), (OMA.S_mo_282373.tower a n).IsTransitive := by
    intro a n
    induction n with
    | zero => exact (ZFSet.isOrdinal_toZFSet a).isTransitive
    | succ n ih => exact ih.powerset
  have hstep : ∀ (a : Ordinal) (n : ℕ),
      OMA.S_mo_282373.tower a n ⊆ OMA.S_mo_282373.tower a (n + 1) :=
    fun a n => (htr a n).subset_powerset
  have hmonoN : ∀ (a : Ordinal) (n m : ℕ), n ≤ m →
      OMA.S_mo_282373.tower a n ⊆ OMA.S_mo_282373.tower a m := by
    intro a n m hnm
    induction m, hnm using Nat.le_induction with
    | base => exact fun _ h => h
    | succ m _ ih => exact fun _ h => hstep a m (ih h)
  have hmonoA : ∀ (a b : Ordinal) (n : ℕ), a ≤ b →
      OMA.S_mo_282373.tower a n ⊆ OMA.S_mo_282373.tower b n := by
    intro a b n hab
    induction n with
    | zero => exact Ordinal.toZFSet_monotone hab
    | succ n ih =>
      exact fun z hz => ZFSet.mem_powerset.2 (fun w hw => ih (ZFSet.mem_powerset.1 hz hw))
  intro x
  constructor
  · intro hG
    induction hG with
    | ord a => exact ⟨a, 0, fun _ h => h⟩
    | pair _ _ ihx ihy =>
      obtain ⟨a, n, hxa⟩ := ihx
      obtain ⟨b, m, hyb⟩ := ihy
      refine ⟨max a b, max n m + 1, ?_⟩
      intro z hz
      rw [ZFSet.mem_pair] at hz
      rcases hz with rfl | rfl
      · exact ZFSet.mem_powerset.2 (fun w hw =>
          hmonoN _ _ _ (le_max_left n m) (hmonoA _ _ _ (le_max_left a b) (hxa hw)))
      · exact ZFSet.mem_powerset.2 (fun w hw =>
          hmonoN _ _ _ (le_max_right n m) (hmonoA _ _ _ (le_max_right a b) (hyb hw)))
    | union _ ih =>
      obtain ⟨a, n, h⟩ := ih
      refine ⟨a, n, fun z hz => ?_⟩
      obtain ⟨w, hw, hzw⟩ := ZFSet.mem_sUnion.1 hz
      exact (htr a n).mem_trans hzw (h hw)
    | sub _ hyx ih =>
      obtain ⟨a, n, h⟩ := ih
      exact ⟨a, n, fun z hz => h (hyx hz)⟩
    | power _ ih =>
      obtain ⟨a, n, h⟩ := ih
      exact ⟨a, n + 1, fun z hz =>
        ZFSet.mem_powerset.2 (fun w hw => h (ZFSet.mem_powerset.1 hz hw))⟩
  · rintro ⟨a, n, hx⟩
    have hT : ∀ k : ℕ, OMA.S_mo_282373.G (OMA.S_mo_282373.tower a k) := by
      intro k
      induction k with
      | zero => exact OMA.S_mo_282373.G.ord a
      | succ k ih => exact OMA.S_mo_282373.G.power ih
    exact OMA.S_mo_282373.G.sub (hT n) hx
