import OMAStatements.S_mo_319920
import Mathlib

/-!
The set B of bounded sequences is clopen in the box topology: around any point x, the open box
of radius 1 consists of sequences that are bounded exactly when x is. B contains 0 and misses
the sequence i, so the box power is not connected, hence not path connected.
-/

theorem OMA.solution : type_of% @OMA.S_mo_319920.main := by
  intro h
  have hU : ∀ x : ℕ → ℝ, @IsOpen _ OMA.S_mo_319920.boxTopology
      (Set.pi Set.univ (fun i => Set.Ioo (x i - 1) (x i + 1))) :=
    fun x => TopologicalSpace.isOpen_generateFrom_of_mem
      ⟨fun i => Set.Ioo (x i - 1) (x i + 1), fun _ => isOpen_Ioo, rfl⟩
  have hmem : ∀ x y : ℕ → ℝ, y ∈ Set.pi Set.univ (fun i => Set.Ioo (x i - 1) (x i + 1)) →
      ((∃ M : ℝ, ∀ i, |x i| ≤ M) → (∃ M : ℝ, ∀ i, |y i| ≤ M)) ∧
      ((∃ M : ℝ, ∀ i, |y i| ≤ M) → (∃ M : ℝ, ∀ i, |x i| ≤ M)) := by
    intro x y hy
    have hy' : ∀ i, |y i - x i| ≤ 1 := by
      intro i
      have := hy i (Set.mem_univ i)
      rw [abs_le]
      constructor <;> linarith [this.1, this.2]
    refine ⟨fun ⟨M, hM⟩ => ⟨M + 1, fun i => ?_⟩, fun ⟨M, hM⟩ => ⟨M + 1, fun i => ?_⟩⟩
    · linarith [abs_sub_abs_le_abs_sub (y i) (x i), hy' i, hM i]
    · linarith [abs_sub_abs_le_abs_sub (x i) (y i), abs_sub_comm (x i) (y i), hy' i, hM i]
  have hopen : @IsOpen _ OMA.S_mo_319920.boxTopology {x : ℕ → ℝ | ∃ M : ℝ, ∀ i, |x i| ≤ M} := by
    refine (@isOpen_iff_forall_mem_open (ℕ → ℝ) OMA.S_mo_319920.boxTopology _).2 ?_
    intro x hx
    exact ⟨_, fun y hy => (hmem x y hy).1 hx, hU x, fun i _ => ⟨by linarith, by linarith⟩⟩
  have hcl : @IsOpen _ OMA.S_mo_319920.boxTopology {x : ℕ → ℝ | ∃ M : ℝ, ∀ i, |x i| ≤ M}ᶜ := by
    refine (@isOpen_iff_forall_mem_open (ℕ → ℝ) OMA.S_mo_319920.boxTopology _).2 ?_
    intro x hx
    exact ⟨_, fun y hy hyB => hx ((hmem x y hy).2 hyB), hU x,
      fun i _ => ⟨by linarith, by linarith⟩⟩
  have hc := @PathConnectedSpace.connectedSpace _ OMA.S_mo_319920.boxTopology h
  have hclopen : @IsClopen _ OMA.S_mo_319920.boxTopology
      {x : ℕ → ℝ | ∃ M : ℝ, ∀ i, |x i| ≤ M} :=
    ⟨@IsClosed.mk _ OMA.S_mo_319920.boxTopology _ hcl, hopen⟩
  rcases (@isClopen_iff _ OMA.S_mo_319920.boxTopology
      (@ConnectedSpace.toPreconnectedSpace _ OMA.S_mo_319920.boxTopology hc) _).1 hclopen with
    h0 | h1
  · have : (0 : ℕ → ℝ) ∈ {x : ℕ → ℝ | ∃ M : ℝ, ∀ i, |x i| ≤ M} := ⟨0, fun i => by simp⟩
    rw [h0] at this
    exact this
  · have : (fun i : ℕ => (i : ℝ)) ∈ {x : ℕ → ℝ | ∃ M : ℝ, ∀ i, |x i| ≤ M} := by
      rw [h1]
      exact Set.mem_univ _
    obtain ⟨M, hM⟩ := this
    obtain ⟨n, hn⟩ := exists_nat_gt M
    have := hM n
    rw [abs_of_nonneg (Nat.cast_nonneg n)] at this
    linarith
