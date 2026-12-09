import OMAStatements.S_mo_492094
import Mathlib

open Set

theorem aux492094 {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] [ConnectedSpace Y]
    (A B : Set X) (C D : Set Y) (hCD : Disjoint C D) (hCDu : C ∪ D = Set.univ)
    (hAn : A.Nonempty) (hA : IsPreconnected A) (hB : IsPreconnected B) (b0 : X) (hb0B : b0 ∈ B)
    (hb0A : b0 ∈ closure A) (hC : Dense C) : IsPreconnected (A ×ˢ C ∪ B ×ˢ D) := by
  have hmemC : ∀ x y, y ∈ C → ((x, y) ∈ A ×ˢ C ∪ B ×ˢ D ↔ x ∈ A) := by
    intro x y hy
    simp only [Set.mem_union, Set.mem_prod]
    constructor
    · rintro (⟨h, _⟩ | ⟨_, h⟩)
      · exact h
      · exact (Set.disjoint_left.mp hCD hy h).elim
    · intro h; exact Or.inl ⟨h, hy⟩
  have hmemD : ∀ x y, y ∈ D → ((x, y) ∈ A ×ˢ C ∪ B ×ˢ D ↔ x ∈ B) := by
    intro x y hy
    simp only [Set.mem_union, Set.mem_prod]
    constructor
    · rintro (⟨_, h⟩ | ⟨h, _⟩)
      · exact (Set.disjoint_left.mp hCD h hy).elim
      · exact h
    · intro h; exact Or.inr ⟨h, hy⟩
  have hcases : ∀ y : Y, y ∈ C ∨ y ∈ D := by
    intro y
    have : y ∈ C ∪ D := by rw [hCDu]; trivial
    exact this
  obtain ⟨a0, ha0⟩ := hAn
  have hex : ∀ y : Y, ∃ x, (x, y) ∈ A ×ˢ C ∪ B ×ˢ D := by
    intro y
    rcases hcases y with h | h
    · exact ⟨a0, (hmemC a0 y h).mpr ha0⟩
    · exact ⟨b0, (hmemD b0 y h).mpr hb0B⟩
  have hsl : ∀ U V : Set (X × Y), IsOpen U → IsOpen V → (A ×ˢ C ∪ B ×ˢ D) ⊆ U ∪ V →
      (∀ p ∈ A ×ˢ C ∪ B ×ˢ D, p ∈ U → p ∈ V → False) → ∀ y : Y,
      (∀ x, (x, y) ∈ A ×ˢ C ∪ B ×ˢ D → (x, y) ∈ U) ∨
        (∀ x, (x, y) ∈ A ×ˢ C ∪ B ×ˢ D → (x, y) ∈ V) := by
    intro U V hU hV hsub hdj y
    have gen : ∀ E : Set X, IsPreconnected E → (∀ x, (x, y) ∈ A ×ˢ C ∪ B ×ˢ D ↔ x ∈ E) →
        (∀ x, (x, y) ∈ A ×ˢ C ∪ B ×ˢ D → (x, y) ∈ U) ∨
          (∀ x, (x, y) ∈ A ×ˢ C ∪ B ×ˢ D → (x, y) ∈ V) := by
      intro E hE hiff
      have hU' : IsOpen ((fun x : X => (x, y)) ⁻¹' U) := hU.preimage (by fun_prop)
      have hV' : IsOpen ((fun x : X => (x, y)) ⁻¹' V) := hV.preimage (by fun_prop)
      have := isPreconnected_iff_subset_of_disjoint.mp hE _ _ hU' hV'
        (fun x hx => hsub ((hiff x).mpr hx))
        (Set.eq_empty_iff_forall_notMem.mpr (fun x hx =>
          hdj (x, y) ((hiff x).mpr hx.1) hx.2.1 hx.2.2))
      rcases this with h | h
      · left; intro x hx; exact h ((hiff x).mp hx)
      · right; intro x hx; exact h ((hiff x).mp hx)
    rcases hcases y with h | h
    · exact gen A hA (fun x => hmemC x y h)
    · exact gen B hB (fun x => hmemD x y h)
  have core : ∀ U V : Set (X × Y), IsOpen U → IsOpen V → (A ×ˢ C ∪ B ×ˢ D) ⊆ U ∪ V →
      (∀ p ∈ A ×ˢ C ∪ B ×ˢ D, p ∈ U → p ∈ V → False) →
      IsOpen {y : Y | ∀ x, (x, y) ∈ A ×ˢ C ∪ B ×ˢ D → (x, y) ∈ U} := by
    intro U V hU hV hsub hdj
    rw [isOpen_iff_mem_nhds]
    intro y hy
    rcases hcases y with hyC | hyD
    · have ha_y : (a0, y) ∈ U := hy a0 ((hmemC a0 y hyC).mpr ha0)
      have ht' : IsOpen {y' : Y | (a0, y') ∈ U} := hU.preimage (by fun_prop)
      have easyC : ∀ y' ∈ C, (a0, y') ∈ U → ∀ x, (x, y') ∈ A ×ˢ C ∪ B ×ˢ D → (x, y') ∈ U := by
        intro y' hy' hau
        rcases hsl U V hU hV hsub hdj y' with h | h
        · exact h
        · exact (hdj (a0, y') ((hmemC a0 y' hy').mpr ha0) hau
            (h a0 ((hmemC a0 y' hy').mpr ha0))).elim
      apply Filter.mem_of_superset (ht'.mem_nhds ha_y)
      intro y' hy'
      rcases hcases y' with h' | hD
      · exact easyC y' h' hy'
      · by_contra hcon
        have hv : ∀ x, (x, y') ∈ A ×ˢ C ∪ B ×ˢ D → (x, y') ∈ V := by
          rcases hsl U V hU hV hsub hdj y' with h | h
          · exact absurd h hcon
          · exact h
        have hb0V : (b0, y') ∈ V := hv b0 ((hmemD b0 y' hD).mpr hb0B)
        obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.mp (hV.mem_nhds hb0V)
        obtain ⟨a', ha's, ha'A⟩ := mem_closure_iff_nhds.mp hb0A s hs
        have hopen : IsOpen (interior t ∩ {y'' : Y | (a0, y'') ∈ U}) := isOpen_interior.inter ht'
        have hne : y' ∈ interior t ∩ {y'' : Y | (a0, y'') ∈ U} :=
          ⟨mem_interior_iff_mem_nhds.mpr ht, hy'⟩
        obtain ⟨c, hc, hcC⟩ := hC.inter_open_nonempty _ hopen ⟨y', hne⟩
        have h1 : (a', c) ∈ V := hst ⟨ha's, interior_subset hc.1⟩
        have h2 : (a', c) ∈ U := easyC c hcC hc.2 a' ((hmemC a' c hcC).mpr ha'A)
        exact hdj (a', c) ((hmemC a' c hcC).mpr ha'A) h2 h1
    · have hb_y : (b0, y) ∈ U := hy b0 ((hmemD b0 y hyD).mpr hb0B)
      have ht' : IsOpen {y' : Y | (b0, y') ∈ U} := hU.preimage (by fun_prop)
      apply Filter.mem_of_superset (ht'.mem_nhds hb_y)
      intro y' hy'
      rcases hsl U V hU hV hsub hdj y' with h | h
      · exact h
      · exfalso
        rcases hcases y' with hC' | hD'
        · obtain ⟨s, hs, t, ht, hst⟩ := mem_nhds_prod_iff.mp (hU.mem_nhds hy')
          obtain ⟨a', ha's, ha'A⟩ := mem_closure_iff_nhds.mp hb0A s hs
          have h1 : (a', y') ∈ U := hst ⟨ha's, mem_of_mem_nhds ht⟩
          have hm := (hmemC a' y' hC').mpr ha'A
          exact hdj (a', y') hm h1 (h a' hm)
        · have hm := (hmemD b0 y' hD').mpr hb0B
          exact hdj (b0, y') hm hy' (h b0 hm)
  rw [isPreconnected_iff_subset_of_disjoint]
  intro U V hU hV hsub hdj
  have hdj' : ∀ p ∈ A ×ˢ C ∪ B ×ˢ D, p ∈ U → p ∈ V → False := by
    intro p hp h1 h2
    have : p ∈ (A ×ˢ C ∪ B ×ˢ D) ∩ (U ∩ V) := ⟨hp, h1, h2⟩
    rw [hdj] at this
    exact this
  have o1 := core U V hU hV hsub hdj'
  have o2 := core V U hV hU (by rw [Set.union_comm V U]; exact hsub) (fun p hp h1 h2 => hdj' p hp h2 h1)
  have hh := isPreconnected_iff_subset_of_disjoint.mp (isPreconnected_univ (α := Y)) _ _ o1 o2
    (fun y _ => by
      rcases hsl U V hU hV hsub hdj' y with h | h
      · exact Or.inl h
      · exact Or.inr h)
    (Set.eq_empty_iff_forall_notMem.mpr (fun y hy => by
      obtain ⟨x, hx⟩ := hex y
      exact hdj' (x, y) hx (hy.2.1 x hx) (hy.2.2 x hx)))
  rcases hh with h | h
  · left
    rintro ⟨x, y⟩ hp
    exact h (Set.mem_univ y) x hp
  · right
    rintro ⟨x, y⟩ hp
    exact h (Set.mem_univ y) x hp

theorem OMA.solution : type_of% @OMA.S_mo_492094.main := by
  intro X Y _ _ _ A B C D hAB hABd hCDu hCD hAn hA hB hb hC hD
  obtain ⟨b0, hb0B, hb0A⟩ := hb
  obtain ⟨a0, ha0⟩ := hAn
  constructor
  · exact ⟨⟨(a0, hC.nonempty.some), Or.inl ⟨ha0, hC.nonempty.some_mem⟩⟩,
      aux492094 A B C D hCD hCDu ⟨a0, ha0⟩ hA hB b0 hb0B hb0A hC⟩
  · exact ⟨⟨(a0, hD.nonempty.some), Or.inl ⟨ha0, hD.nonempty.some_mem⟩⟩,
      aux492094 A B D C hCD.symm (by rw [Set.union_comm]; exact hCDu) ⟨a0, ha0⟩ hA hB b0 hb0B hb0A hD⟩
