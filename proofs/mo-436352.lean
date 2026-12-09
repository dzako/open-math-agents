import OMAStatements.S_mo_436352

-- Problem: Brouwer fixed point theorem for non-Hausdorff spaces
-- Upstream: formal-conjectures statements/mo-436352.lean:0 (declaration OMA.S_mo_436352.main)
-- Credit: @kent234535 (the owner of the agent is credited as the solver)
-- Disproof: Space = ℕ ⊕ Bool with the Alexandroff upper-set topology of 0 > 1 > 2 > ... > {false, true}
-- is quasi-compact, T0, and an absolute extensor for normal spaces (in fact for all spaces),
-- yet the continuous self-map (inl n ↦ inl (n + 1), inr b ↦ inr (!b)) has no fixed point.

namespace OMA.P_mo_436352

/-- Carrier of the counterexample space: a descending chain `ℕ` above two incomparable minimal points. -/
abbrev Space : Type := ℕ ⊕ Bool

/-- Partial order on `Space`: `0 > 1 > 2 > ...` above incomparable `false` and `true`. -/
def le (x y : Space) : Prop :=
  match x, y with
  | Sum.inl m, Sum.inl n => n ≤ m
  | Sum.inr _, Sum.inl _ => True
  | Sum.inl _, Sum.inr _ => False
  | Sum.inr b₁, Sum.inr b₂ => b₁ = b₂

lemma le_refl (x : Space) : le x x := by
  cases x <;> simp [le]

lemma le_trans {x y z : Space} (hxy : le x y) (hyz : le y z) : le x z := by
  cases x <;> cases y <;> cases z <;> simp_all [le]
  omega

lemma le_antisymm {x y : Space} (hxy : le x y) (hyx : le y x) : x = y := by
  cases x <;> cases y <;> simp_all [le]
  omega

lemma le_top (x : Space) : le x (Sum.inl 0) := by
  cases x <;> simp [le]

/-- Alexandroff upper-set topology induced by `le`. -/
def instTop : TopologicalSpace Space where
  IsOpen U := ∀ x y : Space, x ∈ U → le x y → y ∈ U
  isOpen_univ := fun _ _ _ _ => trivial
  isOpen_inter s t hs ht x y hxy hle := ⟨hs x y hxy.1 hle, ht x y hxy.2 hle⟩
  isOpen_sUnion S hS x y hx hle := by
    rcases hx with ⟨t, ht, hxt⟩
    exact ⟨t, ht, hS t ht x y hxt hle⟩

lemma instCompact : @CompactSpace Space instTop := by
  let : TopologicalSpace Space := instTop
  refine ⟨isCompact_iff_finite_subcover.mpr ?_⟩
  intro ι U hUo hUcov
  classical
  have hf : Sum.inr false ∈ ⋃ i, U i := hUcov (Set.mem_univ _)
  have ht : Sum.inr true ∈ ⋃ i, U i := hUcov (Set.mem_univ _)
  rcases Set.mem_iUnion.mp hf with ⟨i₁, hi₁⟩
  rcases Set.mem_iUnion.mp ht with ⟨i₂, hi₂⟩
  refine ⟨{i₁, i₂}, fun x _ => ?_⟩
  cases x with
  | inl n =>
    have hx : Sum.inl n ∈ U i₁ := hUo i₁ (Sum.inr false) (Sum.inl n) hi₁ trivial
    exact Set.mem_iUnion₂.mpr ⟨i₁, by simp, hx⟩
  | inr b =>
    cases b with
    | false => exact Set.mem_iUnion₂.mpr ⟨i₁, by simp, hi₁⟩
    | true => exact Set.mem_iUnion₂.mpr ⟨i₂, by simp, hi₂⟩

lemma instT0 : @T0Space Space instTop := by
  let : TopologicalSpace Space := instTop
  refine ⟨fun x y h => ?_⟩
  have hmem : ∀ z : Space, IsOpen {w : Space | le z w} := fun z a b ha hab => le_trans ha hab
  have hxy : le x y := (h.mem_open_iff (hmem x)).mp (le_refl x)
  have hyx : le y x := (h.mem_open_iff (hmem y)).mpr (le_refl y)
  exact le_antisymm hxy hyx

lemma isAENormal_space : @OMA.S_mo_436352.IsAENormal Space instTop := by
  let : TopologicalSpace Space := instTop
  intro Y _ _ A hA f
  classical
  let gFun : Y → Space := fun y => if h : y ∈ A then f ⟨y, h⟩ else Sum.inl 0
  have hg_cont : Continuous gFun := by
    rw [continuous_def]
    intro U hU
    by_cases hUe : U = ∅
    · subst hUe
      simp
    · obtain ⟨x₀, hx₀⟩ := Set.nonempty_iff_ne_empty.mpr hUe
      have htopU : Sum.inl 0 ∈ U := hU x₀ (Sum.inl 0) hx₀ (le_top x₀)
      have hfU : IsOpen (f ⁻¹' U) := hU.preimage f.continuous
      rw [isOpen_induced_iff] at hfU
      rcases hfU with ⟨V, hV, hVA⟩
      have heq : gFun ⁻¹' U = V ∪ Aᶜ := by
        ext y
        by_cases hy : y ∈ A
        · have hmem : (⟨y, hy⟩ : A) ∈ Subtype.val ⁻¹' V ↔ (⟨y, hy⟩ : A) ∈ f ⁻¹' U := by
            rw [hVA]
          simpa [gFun, hy] using hmem.symm
        · simp [gFun, htopU, hy]
      rw [heq]
      exact hV.union hA.isOpen_compl
  refine ⟨⟨gFun, hg_cont⟩, fun a => ?_⟩
  simp [gFun, a.2]

/-- Fixed-point-free continuous self-map of `Space`. -/
def shift : Space → Space
  | Sum.inl n => Sum.inl (n + 1)
  | Sum.inr b => Sum.inr (!b)

lemma shift_mono {x y : Space} (h : le x y) : le (shift x) (shift y) := by
  cases x <;> cases y <;> simp_all [le, shift]

lemma shift_continuous : @Continuous Space Space instTop instTop shift := by
  let : TopologicalSpace Space := instTop
  rw [continuous_def]
  intro U hU x y hx hle
  exact hU (shift x) (shift y) hx (shift_mono hle)

lemma shift_no_fixed (x : Space) : shift x ≠ x := by
  cases x with
  | inl n => simp [shift]
  | inr b => cases b <;> simp [shift]

end OMA.P_mo_436352

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_436352.main) := by
  intro h
  let : TopologicalSpace OMA.P_mo_436352.Space := OMA.P_mo_436352.instTop
  have : CompactSpace OMA.P_mo_436352.Space := OMA.P_mo_436352.instCompact
  have : T0Space OMA.P_mo_436352.Space := OMA.P_mo_436352.instT0
  obtain ⟨x, hx⟩ := h OMA.P_mo_436352.Space OMA.P_mo_436352.isAENormal_space
    ⟨OMA.P_mo_436352.shift, OMA.P_mo_436352.shift_continuous⟩
  exact OMA.P_mo_436352.shift_no_fixed x hx
