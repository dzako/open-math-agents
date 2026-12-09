import OMAStatements.S_mo_389030

/-!
# Proof for mo-389030: Sheaf-like reconstruction of a continuous function

We prove both conjuncts of `OMA.S_mo_389030.main`:
1. Given open partial homeomorphisms `φ x` around each `x : X` and `ψ y` around each
   `y : Y` with locally continuous coordinate maps `f x`:
   - Any continuous reconstruction `F : X → Y` supplies `c = F` satisfying the three
     target, center, and overlap compatibility conditions.
   - Conversely, given `c : X → Y` satisfying those three conditions, the center condition
     and overlap compatibility give `c t = (ψ (c x)).symm (f x (φ x t))` on `(φ x).source`,
     which directly yields both the chart compatibility and continuity of `c`.
2. Setting `f x t := x` gives smooth constant coordinate maps on `Fin 1 → ℝ` that admit
   no global function `F` with `F t = f x t` for all `x, t`.
-/

namespace OMA.P_mo_389030

private lemma forward_dir
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}
    (φ : X → OpenPartialHomeomorph X (Fin n → ℝ))
    (ψ : Y → OpenPartialHomeomorph Y (Fin m → ℝ))
    (hφ : ∀ x, x ∈ (φ x).source)
    (f : X → (Fin n → ℝ) → (Fin m → ℝ))
    (hF_exists : ∃ F : X → Y, Continuous F ∧
      ∀ x t, t ∈ (φ x).source →
        F t ∈ (ψ (F x)).source ∧ ψ (F x) (F t) = f x (φ x t)) :
    ∃ c : X → Y,
      (∀ x t, t ∈ (φ x).source → f x (φ x t) ∈ (ψ (c x)).target) ∧
      (∀ x, ψ (c x) (c x) = f x (φ x x)) ∧
      (∀ x y t, t ∈ (φ x).source → t ∈ (φ y).source →
        (ψ (c x)).symm (f x (φ x t)) = (ψ (c y)).symm (f y (φ y t))) := by
  obtain ⟨F, _, hF⟩ := hF_exists
  refine ⟨F, ?_, ?_, ?_⟩
  · intro x t ht
    obtain ⟨hmem, heq⟩ := hF x t ht
    rw [← heq]
    exact (ψ (F x)).map_source hmem
  · intro x
    exact (hF x x (hφ x)).2
  · intro x y t htx hty
    obtain ⟨hmx, hex⟩ := hF x t htx
    obtain ⟨hmy, hey⟩ := hF y t hty
    rw [← hex, ← hey, (ψ (F x)).left_inv hmx, (ψ (F y)).left_inv hmy]

private lemma backward_dir
    {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {n m : ℕ}
    (φ : X → OpenPartialHomeomorph X (Fin n → ℝ))
    (ψ : Y → OpenPartialHomeomorph Y (Fin m → ℝ))
    (hφ : ∀ x, x ∈ (φ x).source) (hψ : ∀ y, y ∈ (ψ y).source)
    (f : X → (Fin n → ℝ) → (Fin m → ℝ))
    (hf : ∀ x, ContinuousOn (f x) (φ x).target)
    (hc : ∃ c : X → Y,
      (∀ x t, t ∈ (φ x).source → f x (φ x t) ∈ (ψ (c x)).target) ∧
      (∀ x, ψ (c x) (c x) = f x (φ x x)) ∧
      (∀ x y t, t ∈ (φ x).source → t ∈ (φ y).source →
        (ψ (c x)).symm (f x (φ x t)) = (ψ (c y)).symm (f y (φ y t)))) :
    ∃ F : X → Y, Continuous F ∧
      ∀ x t, t ∈ (φ x).source →
        F t ∈ (ψ (F x)).source ∧ ψ (F x) (F t) = f x (φ x t) := by
  obtain ⟨c, htarget, hcenter, hcompat⟩ := hc
  have hrepr : ∀ x t, t ∈ (φ x).source → c t = (ψ (c x)).symm (f x (φ x t)) := by
    intro x t ht
    calc c t
        = (ψ (c t)).symm (ψ (c t) (c t)) := ((ψ (c t)).left_inv (hψ (c t))).symm
      _ = (ψ (c t)).symm (f t (φ t t)) := by rw [hcenter t]
      _ = (ψ (c x)).symm (f x (φ x t)) := hcompat t x t (hφ t) ht
  refine ⟨c, ?_, ?_⟩
  · rw [continuous_iff_continuousAt]
    intro x
    have h1 : ContinuousOn (fun t => f x (φ x t)) (φ x).source :=
      (hf x).comp (φ x).continuousOn (φ x).mapsTo
    have h2 : ContinuousOn (fun t => (ψ (c x)).symm (f x (φ x t))) (φ x).source :=
      (ψ (c x)).continuousOn_symm.comp h1 (fun t ht => htarget x t ht)
    have hnhds : (φ x).source ∈ nhds x := (φ x).open_source.mem_nhds (hφ x)
    have hat : ContinuousAt (fun t => (ψ (c x)).symm (f x (φ x t))) x := h2.continuousAt hnhds
    exact hat.congr (Filter.eventually_of_mem hnhds fun t ht => (hrepr x t ht).symm)
  · intro x t ht
    have htgt := htarget x t ht
    rw [hrepr x t ht]
    exact ⟨(ψ (c x)).map_target htgt, (ψ (c x)).right_inv htgt⟩

end OMA.P_mo_389030

open OMA.S_mo_389030 OMA.P_mo_389030

/-- Full proof of `OMA.S_mo_389030.main`. -/
theorem OMA.solution : type_of% @OMA.S_mo_389030.main := by
  refine ⟨?_, ?_⟩
  · intro X Y _ _ n m φ ψ hφ hψ f hf
    exact ⟨forward_dir φ ψ hφ f, backward_dir φ ψ hφ hψ f hf⟩
  · refine ⟨fun x _ => x, fun _ => contDiff_const, ?_⟩
    rintro ⟨F, hF⟩
    have h0 : F 0 = (0 : Fin 1 → ℝ) := hF 0 0
    have h1 : F 0 = (fun _ => 1 : Fin 1 → ℝ) := hF (fun _ => 1) 0
    have heq : (0 : Fin 1 → ℝ) 0 = (1 : ℝ) := congrFun (h0.symm.trans h1) 0
    norm_num at heq
