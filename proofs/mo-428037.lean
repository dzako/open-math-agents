import OMAStatements.S_mo_428037
import Mathlib

/-!
# Proof for MathOverflow 428037

Proves that `lim_{k → ∞} (1 / k) * log₂(f σ k)` exists for every sign sequence `σ : ℕ → Bool`
by submultiplicativity `f σ (a + b) ≤ f σ a * f σ b` (prefix/suffix splitting injection)
and Fekete's subadditive lemma (`Subadditive.tendsto_lim`).
-/

private lemma f_pos (σ : ℕ → Bool) (k : ℕ) : 0 < OMA.S_mo_428037.f σ k := by
  unfold OMA.S_mo_428037.f
  refine (Set.ncard_pos (s := {w : Fin k → Bool | ∃ n : ℕ, ∀ i : Fin k, w i = σ (n + i)})
    (Set.toFinite _)).mpr ?_
  exact ⟨fun i => σ i.val, 0, fun i => by simp⟩

private lemma f_submul (σ : ℕ → Bool) (a b : ℕ) :
    OMA.S_mo_428037.f σ (a + b) ≤ OMA.S_mo_428037.f σ a * OMA.S_mo_428037.f σ b := by
  let W : ∀ k : ℕ, Set (Fin k → Bool) := fun k =>
    {w : Fin k → Bool | ∃ n : ℕ, ∀ i : Fin k, w i = σ (n + i)}
  let split : (Fin (a + b) → Bool) → (Fin a → Bool) × (Fin b → Bool) := fun w =>
    (fun i : Fin a => w ⟨i.val, by omega⟩, fun j : Fin b => w ⟨a + j.val, by omega⟩)
  have h_inj : Function.Injective split := by
    intro w₁ w₂ h
    ext k
    by_cases hk : k.val < a
    · exact congrFun (congrArg Prod.fst h) ⟨k.val, hk⟩
    · have hEq := congrFun (congrArg Prod.snd h) ⟨k.val - a, by omega⟩
      simpa [split, show a + (k.val - a) = k.val by omega] using hEq
  have h_sub : split '' W (a + b) ⊆ W a ×ˢ W b := by
    rintro _ ⟨w, ⟨n, hw⟩, rfl⟩
    refine ⟨⟨n, fun i => by simpa [split] using hw ⟨i.val, by omega⟩⟩,
      ⟨n + a, fun j => ?_⟩⟩
    simpa [split, add_assoc] using hw ⟨a + j.val, by omega⟩
  unfold OMA.S_mo_428037.f
  change (W (a + b)).ncard ≤ (W a).ncard * (W b).ncard
  rw [← Set.ncard_image_of_injective (W (a + b)) h_inj, ← Set.ncard_prod]
  exact Set.ncard_le_ncard h_sub (Set.toFinite _)

/-- Existence of the topological complexity entropy limit via Fekete's subadditive lemma. -/
theorem OMA.solution : type_of% @OMA.S_mo_428037.main := by
  intro σ
  let u : ℕ → ℝ := fun k => Real.logb 2 (OMA.S_mo_428037.f σ k)
  have hu_nonneg : ∀ k, 0 ≤ u k := fun k => by
    have hf1 : (1 : ℝ) ≤ (OMA.S_mo_428037.f σ k : ℝ) := by exact_mod_cast f_pos σ k
    simpa [u, Real.logb_one] using Real.logb_le_logb_of_le (by norm_num) (by norm_num) hf1
  have hsub : Subadditive u := fun a b => by
    have ha_pos : (0 : ℝ) < (OMA.S_mo_428037.f σ a : ℝ) := by exact_mod_cast f_pos σ a
    have hb_pos : (0 : ℝ) < (OMA.S_mo_428037.f σ b : ℝ) := by exact_mod_cast f_pos σ b
    have hab_pos : (0 : ℝ) < (OMA.S_mo_428037.f σ (a + b) : ℝ) := by exact_mod_cast f_pos σ (a + b)
    have hle : (OMA.S_mo_428037.f σ (a + b) : ℝ) ≤
        (OMA.S_mo_428037.f σ a : ℝ) * (OMA.S_mo_428037.f σ b : ℝ) := by
      exact_mod_cast f_submul σ a b
    calc u (a + b) = Real.logb 2 (OMA.S_mo_428037.f σ (a + b)) := rfl
      _ ≤ Real.logb 2 ((OMA.S_mo_428037.f σ a : ℝ) * (OMA.S_mo_428037.f σ b : ℝ)) :=
          Real.logb_le_logb_of_le (by norm_num) hab_pos hle
      _ = u a + u b := Real.logb_mul ha_pos.ne' hb_pos.ne'
  have hbdd : BddBelow (Set.range fun k => u k / k) :=
    ⟨0, Set.forall_mem_range.mpr fun k => div_nonneg (hu_nonneg k) (Nat.cast_nonneg k)⟩
  exact ⟨hsub.lim, hsub.tendsto_lim hbdd⟩
