import OMAStatements.S_mo_311670
import Mathlib

open OMA.S_mo_311670 in
theorem OMA.solution : type_of% @OMA.S_mo_311670.main := by
  classical
  obtain ⟨c⟩ : Nonempty (ℕ ≃ Sym2 ℕ ⊕ ℕ) := nonempty_equiv_of_countable
  obtain ⟨gr, hgr⟩ : ∃ gr : Set ℕ → Set (Sym2 ℕ), ∀ X q, q ∈ gr X ↔ c.symm (Sum.inl q) ∈ X :=
    ⟨fun X => {q | c.symm (Sum.inl q) ∈ X}, fun _ _ => Iff.rfl⟩
  obtain ⟨np, hnp⟩ : ∃ np : Set ℕ → Set ℕ, ∀ X k, k ∈ np X ↔ c.symm (Sum.inr k) ∈ X :=
    ⟨fun X => {k | c.symm (Sum.inr k) ∈ X}, fun _ _ => Iff.rfl⟩
  obtain ⟨Tame, hTame⟩ : ∃ Tame : Set (Sym2 ℕ) → Prop, ∀ G, Tame G ↔
      ∃ (T : Finset ℕ) (σ : ℕ → Prop) (σ₀ : Prop), ∀ x y, y ∉ T →
        ((x ∈ T → (s(x, y) ∈ G ↔ σ x)) ∧ (x ∉ T → (s(x, y) ∈ G ↔ σ₀))) :=
    ⟨_, fun _ => Iff.rfl⟩
  obtain ⟨InF, hInF⟩ : ∃ InF : Set ℕ → Prop, ∀ X, InF X ↔
      (((np X).Finite ∨ (np X)ᶜ.Finite) ∧ Tame (gr X)) := ⟨_, fun _ => Iff.rfl⟩
  -- tame sets of pairs
  have tame_mono : ∀ (G : Set (Sym2 ℕ)) (T : Finset ℕ) (σ : ℕ → Prop) (σ₀ : Prop),
      (∀ x y, y ∉ T → ((x ∈ T → (s(x, y) ∈ G ↔ σ x)) ∧ (x ∉ T → (s(x, y) ∈ G ↔ σ₀)))) →
      ∀ T' : Finset ℕ, T ⊆ T' →
      ∀ x y, y ∉ T' → ((x ∈ T' → (s(x, y) ∈ G ↔ (if x ∈ T then σ x else σ₀))) ∧
        (x ∉ T' → (s(x, y) ∈ G ↔ σ₀))) := by
    intro G T σ σ₀ h T' hTT' x y hy
    have hy' : y ∉ T := fun h' => hy (hTT' h')
    constructor
    · intro _
      by_cases hx : x ∈ T
      · rw [if_pos hx]
        exact (h x y hy').1 hx
      · rw [if_neg hx]
        exact (h x y hy').2 hx
    · intro hx
      exact (h x y hy').2 (fun h' => hx (hTT' h'))
  have tame_compl : ∀ G, Tame G → Tame Gᶜ := by
    intro G hG
    obtain ⟨T, σ, σ₀, h⟩ := (hTame G).mp hG
    refine (hTame _).mpr ⟨T, fun x => ¬ σ x, ¬ σ₀, ?_⟩
    intro x y hy
    constructor
    · intro hx
      show s(x, y) ∈ Gᶜ ↔ ¬ σ x
      rw [Set.mem_compl_iff, (h x y hy).1 hx]
    · intro hx
      rw [Set.mem_compl_iff, (h x y hy).2 hx]
  have tame_union : ∀ G H, Tame G → Tame H → Tame (G ∪ H) := by
    intro G H hG hH
    obtain ⟨T1, σ, σ₀, h1⟩ := (hTame G).mp hG
    obtain ⟨T2, ρ, ρ₀, h2⟩ := (hTame H).mp hH
    have g1 := tame_mono G T1 σ σ₀ h1 (T1 ∪ T2) Finset.subset_union_left
    have g2 := tame_mono H T2 ρ ρ₀ h2 (T1 ∪ T2) Finset.subset_union_right
    refine (hTame _).mpr ⟨T1 ∪ T2,
      fun x => (if x ∈ T1 then σ x else σ₀) ∨ (if x ∈ T2 then ρ x else ρ₀), σ₀ ∨ ρ₀, ?_⟩
    intro x y hy
    constructor
    · intro hx
      show s(x, y) ∈ G ∪ H ↔ (if x ∈ T1 then σ x else σ₀) ∨ (if x ∈ T2 then ρ x else ρ₀)
      rw [Set.mem_union, (g1 x y hy).1 hx, (g2 x y hy).1 hx]
    · intro hx
      rw [Set.mem_union, (g1 x y hy).2 hx, (g2 x y hy).2 hx]
  have tame_finite : ∀ G : Set (Sym2 ℕ), G.Finite → Tame G := by
    intro G hG
    obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ x y, s(x, y) ∈ G → y ≤ N := by
      refine ⟨hG.toFinset.sup (Sym2.lift ⟨fun a b => max a b, fun a b => max_comm a b⟩), ?_⟩
      intro x y hq
      have h1 : max x y ≤ hG.toFinset.sup (Sym2.lift ⟨fun a b => max a b, fun a b => max_comm a b⟩) :=
        Finset.le_sup (f := Sym2.lift ⟨fun a b => max a b, fun a b => max_comm a b⟩)
          (hG.mem_toFinset.mpr hq)
      exact le_trans (le_max_right x y) h1
    refine (hTame _).mpr ⟨Finset.range (N + 1), fun _ => False, False, ?_⟩
    intro x y hy
    have hn : s(x, y) ∉ G := fun hq => hy (Finset.mem_range.mpr (Nat.lt_succ_of_le (hN x y hq)))
    exact ⟨fun _ => iff_of_false hn id, fun _ => iff_of_false hn id⟩
  have tame_comp : ∀ G H, Tame G → Tame H →
      Tame {q | ∃ a b c', s(a, c') ∈ G ∧ s(c', b) ∈ H ∧ q = s(a, b)} := by
    intro G H hG hH
    obtain ⟨T1, σ1, σ10, h1⟩ := (hTame G).mp hG
    obtain ⟨T2, ρ1, ρ10, h2⟩ := (hTame H).mp hH
    obtain ⟨T, σ, σ₀, ρ, ρ₀, g1, g2⟩ : ∃ (T : Finset ℕ) (σ : ℕ → Prop) (σ₀ : Prop) (ρ : ℕ → Prop) (ρ₀ : Prop),
        (∀ x y, y ∉ T → ((x ∈ T → (s(x, y) ∈ G ↔ σ x)) ∧ (x ∉ T → (s(x, y) ∈ G ↔ σ₀)))) ∧
        (∀ x y, y ∉ T → ((x ∈ T → (s(x, y) ∈ H ↔ ρ x)) ∧ (x ∉ T → (s(x, y) ∈ H ↔ ρ₀)))) :=
      ⟨T1 ∪ T2, _, σ10, _, ρ10, tame_mono G T1 σ1 σ10 h1 (T1 ∪ T2) Finset.subset_union_left,
        tame_mono H T2 ρ1 ρ10 h2 (T1 ∪ T2) Finset.subset_union_right⟩
    obtain ⟨z, hz⟩ : ∃ z : ℕ, z ∉ T := by
      refine ⟨T.sup id + 1, fun h => ?_⟩
      have h' : T.sup id + 1 ≤ T.sup id := Finset.le_sup (f := id) h
      omega
    have A1 : ∀ x y, x ∈ T → y ∉ T → ((∃ c', s(x, c') ∈ G ∧ s(c', y) ∈ H) ↔
        ((∃ c' ∈ T, s(x, c') ∈ G ∧ ρ c') ∨ (σ x ∧ ρ₀))) := by
      intro x y hx hy
      constructor
      · rintro ⟨c', hc1, hc2⟩
        by_cases hc : c' ∈ T
        · exact Or.inl ⟨c', hc, hc1, ((g2 c' y hy).1 hc).mp hc2⟩
        · exact Or.inr ⟨((g1 x c' hc).1 hx).mp hc1, ((g2 c' y hy).2 hc).mp hc2⟩
      · rintro (⟨c', hc, hc1, hc2⟩ | ⟨hs, hr⟩)
        · exact ⟨c', hc1, ((g2 c' y hy).1 hc).mpr hc2⟩
        · exact ⟨z, ((g1 x z hz).1 hx).mpr hs, ((g2 z y hy).2 hz).mpr hr⟩
    have A2 : ∀ x y, x ∈ T → y ∉ T → ((∃ c', s(y, c') ∈ G ∧ s(c', x) ∈ H) ↔
        ((∃ c' ∈ T, σ c' ∧ s(c', x) ∈ H) ∨ (σ₀ ∧ ρ x))) := by
      intro x y hx hy
      constructor
      · rintro ⟨c', hc1, hc2⟩
        by_cases hc : c' ∈ T
        · rw [Sym2.eq_swap] at hc1
          exact Or.inl ⟨c', hc, ((g1 c' y hy).1 hc).mp hc1, hc2⟩
        · rw [Sym2.eq_swap] at hc2
          exact Or.inr ⟨((g1 y c' hc).2 hy).mp hc1, ((g2 x c' hc).1 hx).mp hc2⟩
      · rintro (⟨c', hc, hc1, hc2⟩ | ⟨hs, hr⟩)
        · refine ⟨c', ?_, hc2⟩
          rw [Sym2.eq_swap]
          exact ((g1 c' y hy).1 hc).mpr hc1
        · refine ⟨z, ((g1 y z hz).2 hy).mpr hs, ?_⟩
          rw [Sym2.eq_swap]
          exact ((g2 x z hz).1 hx).mpr hr
    have A3 : ∀ x y, x ∉ T → y ∉ T → ((∃ c', s(x, c') ∈ G ∧ s(c', y) ∈ H) ↔
        ((∃ c' ∈ T, σ c' ∧ ρ c') ∨ (σ₀ ∧ ρ₀))) := by
      intro x y hx hy
      constructor
      · rintro ⟨c', hc1, hc2⟩
        by_cases hc : c' ∈ T
        · rw [Sym2.eq_swap] at hc1
          exact Or.inl ⟨c', hc, ((g1 c' x hx).1 hc).mp hc1, ((g2 c' y hy).1 hc).mp hc2⟩
        · exact Or.inr ⟨((g1 x c' hc).2 hx).mp hc1, ((g2 c' y hy).2 hc).mp hc2⟩
      · rintro (⟨c', hc, hc1, hc2⟩ | ⟨hs, hr⟩)
        · refine ⟨c', ?_, ((g2 c' y hy).1 hc).mpr hc2⟩
          rw [Sym2.eq_swap]
          exact ((g1 c' x hx).1 hc).mpr hc1
        · exact ⟨z, ((g1 x z hz).2 hx).mpr hs, ((g2 z y hy).2 hz).mpr hr⟩
    have hR : ∀ x y, s(x, y) ∈ {q | ∃ a b c', s(a, c') ∈ G ∧ s(c', b) ∈ H ∧ q = s(a, b)} ↔
        ((∃ c', s(x, c') ∈ G ∧ s(c', y) ∈ H) ∨ (∃ c', s(y, c') ∈ G ∧ s(c', x) ∈ H)) := by
      intro x y
      constructor
      · rintro ⟨a, b, c', h1, h2, h3⟩
        rcases Sym2.eq_iff.mp h3 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact Or.inl ⟨c', h1, h2⟩
        · exact Or.inr ⟨c', h1, h2⟩
      · rintro (⟨c', h1, h2⟩ | ⟨c', h1, h2⟩)
        · exact ⟨x, y, c', h1, h2, rfl⟩
        · exact ⟨y, x, c', h1, h2, Sym2.eq_swap⟩
    refine (hTame _).mpr ⟨T,
      fun x => ((∃ c' ∈ T, s(x, c') ∈ G ∧ ρ c') ∨ (σ x ∧ ρ₀)) ∨ ((∃ c' ∈ T, σ c' ∧ s(c', x) ∈ H) ∨ (σ₀ ∧ ρ x)),
      ((∃ c' ∈ T, σ c' ∧ ρ c') ∨ (σ₀ ∧ ρ₀)), ?_⟩
    intro x y hy
    constructor
    · intro hx
      rw [hR, A1 x y hx hy, A2 x y hx hy]
    · intro hx
      rw [hR, A3 x y hx hy, A3 y x hy hx]
      constructor
      · rintro (h | h) <;> exact h
      · exact fun h => Or.inl h
  -- the family of sets of codes
  have inF_compl : ∀ X, InF X → InF Xᶜ := by
    intro X hX
    obtain ⟨h1, h2⟩ := (hInF X).mp hX
    have e1 : np Xᶜ = (np X)ᶜ := Set.ext (fun k => by simp only [hnp, Set.mem_compl_iff])
    have e2 : gr Xᶜ = (gr X)ᶜ := Set.ext (fun q => by simp only [hgr, Set.mem_compl_iff])
    refine (hInF _).mpr ⟨?_, ?_⟩
    · rw [e1, compl_compl]
      exact h1.symm
    · rw [e2]
      exact tame_compl _ h2
  have inF_union : ∀ X Y, InF X → InF Y → InF (X ∪ Y) := by
    intro X Y hX hY
    obtain ⟨h1, h2⟩ := (hInF X).mp hX
    obtain ⟨h3, h4⟩ := (hInF Y).mp hY
    have e1 : np (X ∪ Y) = np X ∪ np Y := Set.ext (fun k => by simp only [hnp, Set.mem_union])
    have e2 : gr (X ∪ Y) = gr X ∪ gr Y := Set.ext (fun q => by simp only [hgr, Set.mem_union])
    refine (hInF _).mpr ⟨?_, ?_⟩
    · rw [e1]
      rcases h1 with h1 | h1
      · rcases h3 with h3 | h3
        · exact Or.inl (h1.union h3)
        · exact Or.inr (h3.subset (Set.compl_subset_compl.mpr Set.subset_union_right))
      · exact Or.inr (h1.subset (Set.compl_subset_compl.mpr Set.subset_union_left))
    · rw [e2]
      exact tame_union _ _ h2 h4
  have inF_finite : ∀ X : Set ℕ, X.Finite → InF X := by
    intro X hX
    refine (hInF _).mpr ⟨Or.inl ?_, tame_finite _ ?_⟩
    · have e : np X = (fun k => c.symm (Sum.inr k)) ⁻¹' X :=
        Set.ext (fun k => by simp only [hnp, Set.mem_preimage])
      rw [e]
      exact hX.preimage (fun a _ b _ hab => Sum.inr_injective (c.symm.injective hab))
    · have e : gr X = (fun q => c.symm (Sum.inl q)) ⁻¹' X :=
        Set.ext (fun q => by simp only [hgr, Set.mem_preimage])
      rw [e]
      exact hX.preimage (fun a _ b _ hab => Sum.inl_injective (c.symm.injective hab))
  -- countably many such sets
  have hFc : {X : Set ℕ | InF X}.Countable := by
    have hnpc : {N : Set ℕ | N.Finite ∨ Nᶜ.Finite}.Countable := by
      have h1 : {N : Set ℕ | N.Finite}.Countable := Set.Countable.setOf_finite
      have h2 : {N : Set ℕ | Nᶜ.Finite}.Countable := by
        refine (h1.image compl).mono ?_
        intro N hN
        exact ⟨Nᶜ, hN, compl_compl N⟩
      exact (h1.union h2).mono (fun N hN => hN)
    have hgc : {G : Set (Sym2 ℕ) | Tame G}.Countable := by
      have hr := Set.countable_range (fun d : Finset ℕ × Finset ℕ × Bool × Finset (Sym2 ℕ) =>
        ({q | ∃ x y, q = s(x, y) ∧ ((x ∈ d.1 ∧ y ∈ d.1 ∧ s(x, y) ∈ d.2.2.2) ∨
          (x ∈ d.1 ∧ y ∉ d.1 ∧ x ∈ d.2.1) ∨ (x ∉ d.1 ∧ y ∈ d.1 ∧ y ∈ d.2.1) ∨
          (x ∉ d.1 ∧ y ∉ d.1 ∧ d.2.2.1 = true))} : Set (Sym2 ℕ)))
      refine hr.mono ?_
      intro G hG
      obtain ⟨T, σ, σ₀, h⟩ := (hTame G).mp hG
      refine ⟨(T, T.filter σ, decide σ₀, T.sym2.filter (fun q => q ∈ G)), ?_⟩
      ext q
      constructor
      · rintro ⟨x, y, rfl, h1 | h1 | h1 | h1⟩
        · exact (Finset.mem_filter.mp h1.2.2).2
        · exact ((h x y h1.2.1).1 h1.1).mpr (Finset.mem_filter.mp h1.2.2).2
        · rw [Sym2.eq_swap]
          exact ((h y x h1.1).1 h1.2.1).mpr (Finset.mem_filter.mp h1.2.2).2
        · exact ((h x y h1.2.1).2 h1.1).mpr (of_decide_eq_true h1.2.2)
      · revert q
        refine Sym2.ind (fun x y => ?_)
        intro hq
        refine ⟨x, y, rfl, ?_⟩
        by_cases hx : x ∈ T <;> by_cases hy : y ∈ T
        · exact Or.inl ⟨hx, hy, Finset.mem_filter.mpr ⟨Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩, hq⟩⟩
        · exact Or.inr (Or.inl ⟨hx, hy, Finset.mem_filter.mpr ⟨hx, ((h x y hy).1 hx).mp hq⟩⟩)
        · refine Or.inr (Or.inr (Or.inl ⟨hx, hy, Finset.mem_filter.mpr ⟨hy, ((h y x hx).1 hy).mp ?_⟩⟩))
          rw [Sym2.eq_swap]
          exact hq
        · exact Or.inr (Or.inr (Or.inr ⟨hx, hy, decide_eq_true (((h x y hy).2 hx).mp hq)⟩))
    have hΦ : ∀ X : Set ℕ, X = {n | Sum.elim (fun q => q ∈ gr X) (fun k => k ∈ np X) (c n)} := by
      intro X
      ext n
      have hn : c.symm (c n) = n := c.symm_apply_apply n
      rw [Set.mem_setOf_eq]
      rcases h : c n with q | k
      · rw [Sum.elim_inl, hgr, ← h, hn]
      · rw [Sum.elim_inr, hnp, ← h, hn]
    have himg := (hnpc.prod hgc).image
      (fun p : Set ℕ × Set (Sym2 ℕ) => {n | Sum.elim (fun q => q ∈ p.2) (fun k => k ∈ p.1) (c n)})
    refine himg.mono ?_
    intro X hX
    obtain ⟨h1, h2⟩ := (hInF X).mp hX
    exact ⟨(np X, gr X), ⟨h1, h2⟩, (hΦ X).symm⟩
  -- sets that are a pair or a singleton, and the other sets of the family
  obtain ⟨pairSet, hpairSet⟩ : ∃ pairSet : Sym2 ℕ → Set ℕ, ∀ q t, t ∈ pairSet q ↔ t ∈ q :=
    ⟨fun q => {t | t ∈ q}, fun _ _ => Iff.rfl⟩
  have pair_fin : ∀ q, (pairSet q).Finite := by
    intro q
    refine Sym2.ind (fun x y => ?_) q
    refine ((Set.finite_singleton y).insert x).subset ?_
    intro t ht
    rcases Sym2.mem_iff.mp ((hpairSet _ t).mp ht) with h | h
    · exact Or.inl h
    · exact Or.inr h
  have pair_inj : ∀ q q', pairSet q = pairSet q' → q = q' := by
    intro q q' h
    apply Sym2.ext
    intro t
    rw [← hpairSet, ← hpairSet, h]
  obtain ⟨NP, hNP⟩ : ∃ NP : Set (Set ℕ), ∀ X, X ∈ NP ↔ (InF X ∧ ∀ q, X ≠ pairSet q) :=
    ⟨{X | InF X ∧ ∀ q, X ≠ pairSet q}, fun _ => Iff.rfl⟩
  have cosing : ∀ i : ℕ, ({i}ᶜ : Set ℕ) ∈ NP := by
    intro i
    refine (hNP _).mpr ⟨inF_compl _ (inF_finite _ (Set.finite_singleton i)), ?_⟩
    intro q
    refine Sym2.ind (fun x y => ?_) q
    intro hq
    have h1 : i + 1 ∈ pairSet s(x, y) := by
      rw [← hq]
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      omega
    have h2 : i + 2 ∈ pairSet s(x, y) := by
      rw [← hq]
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      omega
    have h3 : i + 3 ∈ pairSet s(x, y) := by
      rw [← hq]
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      omega
    rw [hpairSet, Sym2.mem_iff] at h1 h2 h3
    omega
  have hNPc : Countable ↥NP := (hFc.mono (fun X hX => ((hNP X).mp hX).1)).to_subtype
  have hNPi : Infinite ↥NP := Set.infinite_coe_iff.mpr
    (Set.infinite_of_injective_forall_mem (f := fun i : ℕ => ({i}ᶜ : Set ℕ))
      (fun i j h => Set.singleton_injective (compl_injective h)) cosing)
  obtain ⟨d⟩ : Nonempty (ℕ ≃ ↥NP) := nonempty_equiv_of_countable
  obtain ⟨ext, hext⟩ : ∃ ext : ℕ → Set ℕ,
      ∀ n, ext n = Sum.elim pairSet (fun k => ((d k : ↥NP) : Set ℕ)) (c n) := ⟨_, fun _ => rfl⟩
  have ext_inl : ∀ q, ext (c.symm (Sum.inl q)) = pairSet q := by
    intro q
    rw [hext, c.apply_symm_apply, Sum.elim_inl]
  have ext_inr : ∀ k, ext (c.symm (Sum.inr k)) = ((d k : ↥NP) : Set ℕ) := by
    intro k
    rw [hext, c.apply_symm_apply, Sum.elim_inr]
  have ext_inj : Function.Injective ext := by
    intro m n h
    have hm := hext m
    have hn := hext n
    rcases hcm : c m with q | k <;> rcases hcn : c n with q' | k'
    · rw [hcm, Sum.elim_inl] at hm
      rw [hcn, Sum.elim_inl] at hn
      have e : q = q' := pair_inj _ _ (by rw [← hm, ← hn, h])
      apply c.injective
      rw [hcm, hcn, e]
    · rw [hcm, Sum.elim_inl] at hm
      rw [hcn, Sum.elim_inr] at hn
      exact absurd (by rw [← hn, ← h, hm] : ((d k' : ↥NP) : Set ℕ) = pairSet q)
        (((hNP _).mp (d k').2).2 q)
    · rw [hcm, Sum.elim_inr] at hm
      rw [hcn, Sum.elim_inl] at hn
      exact absurd (by rw [← hm, h, hn] : ((d k : ↥NP) : Set ℕ) = pairSet q')
        (((hNP _).mp (d k).2).2 q')
    · rw [hcm, Sum.elim_inr] at hm
      rw [hcn, Sum.elim_inr] at hn
      have e : d k = d k' := Subtype.ext (by rw [← hm, ← hn, h])
      apply c.injective
      rw [hcm, hcn, d.injective e]
  have ext_inF : ∀ n, InF (ext n) := by
    intro n
    rw [hext]
    rcases c n with q | k
    · rw [Sum.elim_inl]
      exact inF_finite _ (pair_fin q)
    · rw [Sum.elim_inr]
      exact ((hNP _).mp (d k).2).1
  have ext_surj : ∀ X, InF X → ∃ n, ext n = X := by
    intro X hX
    by_cases h : ∃ q, X = pairSet q
    · obtain ⟨q, rfl⟩ := h
      exact ⟨c.symm (Sum.inl q), ext_inl q⟩
    · have hXN : X ∈ NP := (hNP X).mpr ⟨hX, fun q hq => h ⟨q, hq⟩⟩
      refine ⟨c.symm (Sum.inr (d.symm ⟨X, hXN⟩)), ?_⟩
      rw [ext_inr, d.apply_symm_apply]
  have ext_pair' : ∀ a b t, t ∈ ext (c.symm (Sum.inl s(a, b))) ↔ t = a ∨ t = b := by
    intro a b t
    rw [ext_inl, hpairSet, Sym2.mem_iff]
  have ext_pair : ∀ m a b, (∀ t, t ∈ ext m ↔ t = a ∨ t = b) → m = c.symm (Sum.inl s(a, b)) := by
    intro m a b h
    apply ext_inj
    ext t
    rw [h, ext_pair']
  -- the set of pair codes built from two sets of the family
  have inF_rp : ∀ X Y Z : Set ℕ, InF X → InF Y →
      (∀ m, m ∈ Z ↔ ∃ k l a b c', k ∈ X ∧ l ∈ Y ∧ (∀ t, t ∈ ext k ↔ t = a ∨ t = c') ∧
        (∀ t, t ∈ ext l ↔ t = c' ∨ t = b) ∧ (∀ t, t ∈ ext m ↔ t = a ∨ t = b)) → InF Z := by
    intro X Y Z hX hY hZ
    obtain ⟨-, h2⟩ := (hInF X).mp hX
    obtain ⟨-, h4⟩ := (hInF Y).mp hY
    refine (hInF _).mpr ⟨Or.inl ?_, ?_⟩
    · refine Set.finite_empty.subset ?_
      intro k hk
      exfalso
      obtain ⟨k', l, a, b, c', -, -, -, -, h5⟩ := (hZ _).mp ((hnp Z k).mp hk)
      exact Sum.inr_ne_inl (c.symm.injective (ext_pair _ a b h5))
    · have e : gr Z = {q | ∃ a b c', s(a, c') ∈ gr X ∧ s(c', b) ∈ gr Y ∧ q = s(a, b)} := by
        ext q
        rw [hgr, hZ, Set.mem_setOf_eq]
        constructor
        · rintro ⟨k, l, a, b, c', hk, hl, h5, h6, h7⟩
          have e1 := ext_pair k a c' h5
          have e2 := ext_pair l c' b h6
          have e3 := ext_pair _ a b h7
          have e4 : q = s(a, b) := Sum.inl_injective (c.symm.injective e3)
          refine ⟨a, b, c', ?_, ?_, e4⟩
          · rw [hgr, ← e1]
            exact hk
          · rw [hgr, ← e2]
            exact hl
        · rintro ⟨a, b, c', h5, h6, rfl⟩
          exact ⟨c.symm (Sum.inl s(a, c')), c.symm (Sum.inl s(c', b)), a, b, c', (hgr _ _).mp h5,
            (hgr _ _).mp h6, ext_pair' a c', ext_pair' c' b, ext_pair' a b⟩
      rw [e]
      exact tame_comp _ _ h2 h4
  -- unions of the sets coded by the members of a set of the family
  have inF_bigU : ∀ X U : Set ℕ, InF X → (∀ z, z ∈ U ↔ ∃ i ∈ X, z ∈ ext i) → InF U := by
    intro X U hX hU
    obtain ⟨h1, h2⟩ := (hInF X).mp hX
    obtain ⟨T, σ, σ₀, h⟩ := (hTame _).mp h2
    have cof : ∀ T' : Finset ℕ, (∀ y, y ∉ T' → y ∈ U) → InF U := by
      intro T' hT'
      have h3 : InF Uᶜ := inF_finite _ (T'.finite_toSet.subset (fun y hy => by
        by_contra hy'
        exact hy (hT' y hy')))
      have h4 := inF_compl _ h3
      rwa [compl_compl] at h4
    by_cases hs0 : σ₀
    · refine cof T (fun y hy => (hU y).mpr ⟨c.symm (Sum.inl s(y, y)), ?_, ?_⟩)
      · exact (hgr X _).mp (((h y y hy).2 hy).mpr hs0)
      · rw [ext_inl, hpairSet]
        exact Sym2.mem_mk_left y y
    by_cases hs : ∃ x ∈ T, σ x
    · obtain ⟨x, hx, hsx⟩ := hs
      refine cof T (fun y hy => (hU y).mpr ⟨c.symm (Sum.inl s(x, y)), ?_, ?_⟩)
      · exact (hgr X _).mp (((h x y hy).1 hx).mpr hsx)
      · rw [ext_inl, hpairSet]
        exact Sym2.mem_mk_right x y
    rcases h1 with h1 | h1
    swap
    · obtain ⟨i, hi⟩ : ∃ i : ℕ, d.symm ⟨{i}ᶜ, cosing i⟩ ∈ np X := by
        by_contra hcon
        push_neg at hcon
        exact (Set.infinite_of_injective_forall_mem (f := fun i : ℕ => d.symm ⟨{i}ᶜ, cosing i⟩)
          (fun i j hij => Set.singleton_injective (compl_injective
            (congrArg Subtype.val (d.symm.injective hij))))
          (fun i => hcon i)) h1
      refine cof {i} (fun y hy => (hU y).mpr
        ⟨c.symm (Sum.inr (d.symm ⟨{i}ᶜ, cosing i⟩)), (hnp X _).mp hi, ?_⟩)
      rw [ext_inr, d.apply_symm_apply]
      show y ∈ ({i}ᶜ : Set ℕ)
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      exact fun hyi => hy (Finset.mem_singleton.mpr hyi)
    · have hgrT : ∀ q, q ∈ gr X → q ∈ T.sym2 := by
        intro q
        refine Sym2.ind (fun x y => ?_) q
        intro hq
        have hy : y ∈ T := by
          by_contra hy
          by_cases hx : x ∈ T
          · exact hs ⟨x, hx, ((h x y hy).1 hx).mp hq⟩
          · exact hs0 (((h x y hy).2 hx).mp hq)
        have hx : x ∈ T := by
          by_contra hx
          rw [Sym2.eq_swap] at hq
          exact hs ⟨y, hy, ((h y x hx).1 hy).mp hq⟩
        exact Finset.mk_mem_sym2_iff.mpr ⟨hx, hy⟩
      have hXfin : X.Finite := by
        refine ((T.sym2.finite_toSet.image (fun q => c.symm (Sum.inl q))).union
          (h1.image (fun k => c.symm (Sum.inr k)))).subset ?_
        intro n hn
        rcases hcn : c n with q | k
        · refine Or.inl ⟨q, hgrT q ((hgr X q).mpr ?_), ?_⟩
          · rw [← hcn, c.symm_apply_apply]
            exact hn
          · show c.symm (Sum.inl q) = n
            rw [← hcn, c.symm_apply_apply]
        · refine Or.inr ⟨k, (hnp X k).mpr ?_, ?_⟩
          · rw [← hcn, c.symm_apply_apply]
            exact hn
          · show c.symm (Sum.inr k) = n
            rw [← hcn, c.symm_apply_apply]
      have fin_union : ∀ I : Finset ℕ, InF {z | ∃ i ∈ I, z ∈ ext i} := by
        intro I
        refine Finset.induction_on I ?_ ?_
        · have e : {z : ℕ | ∃ i ∈ (∅ : Finset ℕ), z ∈ ext i} = ∅ := by
            ext z
            simp
          rw [e]
          exact inF_finite _ Set.finite_empty
        · intro a I' _ ih
          have e : {z : ℕ | ∃ i ∈ insert a I', z ∈ ext i} = ext a ∪ {z | ∃ i ∈ I', z ∈ ext i} := by
            ext z
            simp
          rw [e]
          exact inF_union _ _ (ext_inF a) ih
      have hUe : U = {z | ∃ i ∈ hXfin.toFinset, z ∈ ext i} := by
        ext z
        rw [hU]
        simp
      rw [hUe]
      exact fin_union _
  -- the model
  obtain ⟨U0, hU0⟩ : ∃ n, ext n = Set.univ := ext_surj _ (by
    have h := inF_compl _ (inF_finite _ Set.finite_empty)
    rwa [Set.compl_empty] at h)
  obtain ⟨c1, hc1⟩ : ∃ c1 : ℕ → ℕ, ∀ k t, t ∈ ext (c1 k) ↔ t = k := by
    refine ⟨fun k => c.symm (Sum.inl s(k, k)), fun k t => ?_⟩
    show t ∈ ext (c.symm (Sum.inl s(k, k))) ↔ t = k
    rw [ext_pair' k k t]
    exact or_self_iff
  obtain ⟨mem, hmem1, hmem2, hmem3⟩ : ∃ mem : Option ℕ → Option ℕ → Prop,
      (∀ m n : ℕ, mem (some m) (some n) ↔ m ∈ ext n) ∧
      (∀ m : ℕ, mem (some m) none ↔ ∃ a, m = c1 (c1 a)) ∧
      (∀ x : Option ℕ, ¬ mem none x) := by
    refine ⟨fun x y => ∃ m, x = some m ∧ ((∃ n, y = some n ∧ m ∈ ext n) ∨ (y = none ∧ ∃ a, m = c1 (c1 a))),
      ?_, ?_, ?_⟩
    · intro m n
      constructor
      · rintro ⟨m', hm', (⟨n', hn', h⟩ | ⟨hn', -⟩)⟩
        · cases hm'
          cases hn'
          exact h
        · cases hn'
      · intro h
        exact ⟨m, rfl, Or.inl ⟨n, rfl, h⟩⟩
    · intro m
      constructor
      · rintro ⟨m', hm', (⟨n', hn', -⟩ | ⟨-, h⟩)⟩
        · cases hn'
        · cases hm'
          exact h
      · intro h
        exact ⟨m, rfl, Or.inr ⟨rfl, h⟩⟩
    · rintro x ⟨m, hm, -⟩
      cases hm
  have memA : ∀ t : Option ℕ, mem t (some U0) ↔ ∃ m, t = some m := by
    intro t
    cases t with
    | none => exact ⟨fun h => absurd h (hmem3 _), fun ⟨m, hm⟩ => by cases hm⟩
    | some m =>
      exact ⟨fun _ => ⟨m, rfl⟩, fun _ => (hmem1 m U0).mpr (by rw [hU0]; exact Set.mem_univ m)⟩
  have mem_some : ∀ (t : Option ℕ) (n : ℕ), mem t (some n) ↔ ∃ m, t = some m ∧ m ∈ ext n := by
    intro t n
    cases t with
    | none => exact ⟨fun h => absurd h (hmem3 _), fun ⟨m, hm, _⟩ => by cases hm⟩
    | some m =>
      exact ⟨fun h => ⟨m, rfl, (hmem1 m n).mp h⟩,
        fun ⟨m', hm', h⟩ => by cases hm'; exact (hmem1 m n).mpr h⟩
  have mem_c1 : ∀ (t : Option ℕ) (k : ℕ), mem t (some (c1 k)) ↔ t = some k := by
    intro t k
    rw [mem_some]
    constructor
    · rintro ⟨m, rfl, hm⟩
      rw [(hc1 k m).mp hm]
    · intro h
      exact ⟨k, h, (hc1 k k).mpr rfl⟩
  have pair_self : ∀ n : ℕ, IsPair mem (some (c1 (c1 n))) (some n) (some n) := by
    intro n
    refine ⟨some (c1 n), some (c1 n), ?_, ?_, ?_⟩
    · intro t
      rw [mem_c1]
      exact or_self_iff.symm
    · intro t
      exact mem_c1 t n
    · intro t
      rw [mem_c1]
      exact or_self_iff.symm
  have japp : ∀ a b : Option ℕ, JApp mem none a b ↔ ∃ n, a = some n ∧ b = some n := by
    intro a b
    constructor
    · rintro ⟨x, hx, u, v, h1, h2, h3⟩
      cases x with
      | none => exact absurd hx (hmem3 _)
      | some m =>
        obtain ⟨n, rfl⟩ := (hmem2 m).mp hx
        have hu : u = some (c1 n) := (mem_c1 u (c1 n)).mp ((h1 u).mpr (Or.inl rfl))
        have hv : v = some (c1 n) := (mem_c1 v (c1 n)).mp ((h1 v).mpr (Or.inr rfl))
        subst hu
        subst hv
        have ha : a = some n := (mem_c1 a n).mp ((h2 a).mpr rfl)
        have hb : b = some n := (mem_c1 b n).mp ((h3 b).mpr (Or.inr rfl))
        exact ⟨n, ha, hb⟩
    · rintro ⟨n, rfl, rfl⟩
      exact ⟨some (c1 (c1 n)), (hmem2 _).mpr ⟨n, rfl⟩, pair_self n⟩
  have lift2 : ∀ (k a b : ℕ), (∀ t, t ∈ ext k ↔ t = a ∨ t = b) →
      ∀ t : Option ℕ, mem t (some k) ↔ t = some a ∨ t = some b := by
    intro k a b h t
    rw [mem_some]
    constructor
    · rintro ⟨m, rfl, hm⟩
      rcases (h m).mp hm with h' | h'
      · exact Or.inl (congrArg some h')
      · exact Or.inr (congrArg some h')
    · rintro (h' | h')
      · exact ⟨a, h', (h a).mpr (Or.inl rfl)⟩
      · exact ⟨b, h', (h b).mpr (Or.inr rfl)⟩
  have unlift2 : ∀ (k : ℕ) (a b : Option ℕ), (∀ t, mem t (some k) ↔ t = a ∨ t = b) →
      ∃ a' b', a = some a' ∧ b = some b' ∧ ∀ t, t ∈ ext k ↔ t = a' ∨ t = b' := by
    intro k a b h
    obtain ⟨a', ha', -⟩ := (mem_some a k).mp ((h a).mpr (Or.inl rfl))
    obtain ⟨b', hb', -⟩ := (mem_some b k).mp ((h b).mpr (Or.inr rfl))
    subst ha'
    subst hb'
    refine ⟨a', b', rfl, rfl, ?_⟩
    intro t
    rw [← hmem1, h]
    constructor
    · rintro (h' | h')
      · exact Or.inl (Option.some.inj h')
      · exact Or.inr (Option.some.inj h')
    · rintro (h' | h')
      · exact Or.inl (congrArg some h')
      · exact Or.inr (congrArg some h')
  refine ⟨Option ℕ, mem, none, some U0, ⟨some 0, (memA _).mpr ⟨0, rfl⟩⟩, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- FieldProp
    intro x hx
    cases x with
    | none => exact absurd hx (hmem3 _)
    | some m =>
      obtain ⟨n, rfl⟩ := (hmem2 m).mp hx
      refine ⟨some n, (memA _).mpr ⟨n, rfl⟩, some n, ?_, pair_self n⟩
      intro t ht
      obtain ⟨m', hm', -⟩ := (mem_some t n).mp ht
      exact (memA _).mpr ⟨m', hm'⟩
  · -- ExtProp
    intro a b _ _ ja jb h1 h2 h3
    obtain ⟨n, -, hja⟩ := (japp a ja).mp h1
    obtain ⟨n', -, hjb⟩ := (japp b jb).mp h2
    subst hja
    subst hjb
    have e : ext n = ext n' := by
      ext t
      rw [← hmem1, ← hmem1]
      exact h3 (some t)
    rw [ext_inj e]
  · -- FuncProp
    intro a ha
    obtain ⟨n, hn⟩ := (memA a).mp ha
    subst hn
    refine ⟨some n, (japp _ _).mpr ⟨n, rfl, rfl⟩, ?_⟩
    intro b hb
    obtain ⟨n', hn', hb'⟩ := (japp _ _).mp hb
    cases hn'
    exact hb'
  · -- SingletonsProp
    intro a ha
    obtain ⟨n, hn⟩ := (memA a).mp ha
    subst hn
    exact ⟨some (c1 n), fun x => mem_c1 x n, some (c1 n), (memA _).mpr ⟨_, rfl⟩,
      (japp _ _).mpr ⟨_, rfl, rfl⟩⟩
  · -- ComplementsProp
    intro a ha
    obtain ⟨n, hn⟩ := (memA a).mp ha
    subst hn
    obtain ⟨m, hm⟩ := ext_surj _ (inF_compl _ (ext_inF n))
    refine ⟨some m, ?_, some m, (memA _).mpr ⟨_, rfl⟩, (japp _ _).mpr ⟨_, rfl, rfl⟩⟩
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi', hi⟩ := (mem_some x m).mp hx
      subst hi'
      rw [hm] at hi
      refine ⟨(memA _).mpr ⟨i, rfl⟩, some n, (japp _ _).mpr ⟨n, rfl, rfl⟩, ?_⟩
      intro h'
      exact hi ((hmem1 i n).mp h')
    · rintro ⟨hxA, ja, hja, hx⟩
      obtain ⟨i, hi⟩ := (memA x).mp hxA
      subst hi
      obtain ⟨n', hn', hja'⟩ := (japp _ _).mp hja
      cases hn'
      subst hja'
      refine (hmem1 i m).mpr ?_
      rw [hm]
      exact fun h' => hx ((hmem1 i n).mpr h')
  · -- BinUnionProp
    intro a b ha hb
    obtain ⟨n, hn⟩ := (memA a).mp ha
    obtain ⟨n', hn'⟩ := (memA b).mp hb
    subst hn
    subst hn'
    obtain ⟨m, hm⟩ := ext_surj _ (inF_union _ _ (ext_inF n) (ext_inF n'))
    refine ⟨some m, ?_, some m, (memA _).mpr ⟨_, rfl⟩, (japp _ _).mpr ⟨_, rfl, rfl⟩⟩
    intro x
    constructor
    · intro hx
      obtain ⟨i, hi', hi⟩ := (mem_some x m).mp hx
      subst hi'
      rw [hm] at hi
      rcases hi with hi | hi
      · exact Or.inl ⟨some n, (japp _ _).mpr ⟨n, rfl, rfl⟩, (hmem1 i n).mpr hi⟩
      · exact Or.inr ⟨some n', (japp _ _).mpr ⟨n', rfl, rfl⟩, (hmem1 i n').mpr hi⟩
    · rintro (⟨ja, hja, hx⟩ | ⟨jb, hjb, hx⟩)
      · obtain ⟨k, hk, hja'⟩ := (japp _ _).mp hja
        cases hk
        subst hja'
        obtain ⟨i, hi', hi⟩ := (mem_some x _).mp hx
        subst hi'
        refine (hmem1 i m).mpr ?_
        rw [hm]
        exact Or.inl hi
      · obtain ⟨k, hk, hjb'⟩ := (japp _ _).mp hjb
        cases hk
        subst hjb'
        obtain ⟨i, hi', hi⟩ := (mem_some x _).mp hx
        subst hi'
        refine (hmem1 i m).mpr ?_
        rw [hm]
        exact Or.inr hi
  · -- SetUnionProp
    intro x hx
    obtain ⟨n, hn⟩ := (memA x).mp hx
    subst hn
    obtain ⟨U, hU⟩ : ∃ U : Set ℕ, ∀ z, z ∈ U ↔ ∃ i ∈ ext n, z ∈ ext i :=
      ⟨{z | ∃ i ∈ ext n, z ∈ ext i}, fun _ => Iff.rfl⟩
    obtain ⟨m, hm⟩ := ext_surj U (inF_bigU (ext n) U (ext_inF n) hU)
    refine ⟨some m, ?_, some m, (memA _).mpr ⟨_, rfl⟩, (japp _ _).mpr ⟨_, rfl, rfl⟩⟩
    intro z
    constructor
    · intro hz
      obtain ⟨i, hi', hi⟩ := (mem_some z m).mp hz
      subst hi'
      rw [hm] at hi
      obtain ⟨i', hi1, hi2⟩ := (hU i).mp hi
      exact ⟨some i', some n, some i', (japp _ _).mpr ⟨n, rfl, rfl⟩, (hmem1 _ _).mpr hi1,
        (japp _ _).mpr ⟨i', rfl, rfl⟩, (hmem1 _ _).mpr hi2⟩
    · rintro ⟨m', jx, jm, h1, h2, h3, h4⟩
      obtain ⟨k, hk, hjx⟩ := (japp _ _).mp h1
      cases hk
      subst hjx
      obtain ⟨k', hm', hjm⟩ := (japp _ _).mp h3
      subst hm'
      subst hjm
      obtain ⟨i, hi', hi⟩ := (mem_some z _).mp h4
      subst hi'
      refine (hmem1 i m).mpr ?_
      rw [hm]
      exact (hU i).mpr ⟨k', (hmem1 _ _).mp h2, hi⟩
  · -- UnordRelProdProp
    intro x y hx hy
    obtain ⟨n, hn⟩ := (memA x).mp hx
    obtain ⟨n', hn'⟩ := (memA y).mp hy
    subst hn
    subst hn'
    obtain ⟨Z, hZ⟩ : ∃ Z : Set ℕ, ∀ m, m ∈ Z ↔ ∃ k l a b c', k ∈ ext n ∧ l ∈ ext n' ∧
        (∀ t, t ∈ ext k ↔ t = a ∨ t = c') ∧ (∀ t, t ∈ ext l ↔ t = c' ∨ t = b) ∧
        (∀ t, t ∈ ext m ↔ t = a ∨ t = b) := ⟨_, fun _ => Iff.rfl⟩
    obtain ⟨m₀, hm₀⟩ := ext_surj Z (inF_rp _ _ Z (ext_inF n) (ext_inF n') hZ)
    refine ⟨some m₀, ?_, some m₀, (memA _).mpr ⟨_, rfl⟩, (japp _ _).mpr ⟨_, rfl, rfl⟩⟩
    intro m
    constructor
    · intro hm
      obtain ⟨i, hi', hi⟩ := (mem_some m m₀).mp hm
      subst hi'
      rw [hm₀] at hi
      obtain ⟨k, l, a, b, c', hk, hl, h1, h2, h3⟩ := (hZ i).mp hi
      exact ⟨some k, some l, some a, some b, some c', some n, some n', some k, some l, some i,
        (japp _ _).mpr ⟨_, rfl, rfl⟩, (japp _ _).mpr ⟨_, rfl, rfl⟩, (hmem1 _ _).mpr hk,
        (hmem1 _ _).mpr hl, (japp _ _).mpr ⟨_, rfl, rfl⟩, lift2 k a c' h1,
        (japp _ _).mpr ⟨_, rfl, rfl⟩, lift2 l c' b h2, (japp _ _).mpr ⟨_, rfl, rfl⟩, lift2 i a b h3⟩
    · rintro ⟨k, l, a, b, c', jx, jy, jk, jl, jm, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10⟩
      obtain ⟨_, e1, hjx⟩ := (japp _ _).mp h1
      cases e1
      subst hjx
      obtain ⟨_, e2, hjy⟩ := (japp _ _).mp h2
      cases e2
      subst hjy
      obtain ⟨k', hk', hjk⟩ := (japp _ _).mp h5
      subst hk'
      subst hjk
      obtain ⟨l', hl', hjl⟩ := (japp _ _).mp h7
      subst hl'
      subst hjl
      obtain ⟨i, hi', hjm⟩ := (japp _ _).mp h9
      subst hi'
      subst hjm
      obtain ⟨a', c'', ha', hc'', hk1⟩ := unlift2 k' a c' h6
      subst ha'
      subst hc''
      obtain ⟨c''', b', hcc, hb', hl1⟩ := unlift2 l' (some c'') b h8
      cases hcc
      subst hb'
      obtain ⟨a'', b'', haa, hbb, hi1⟩ := unlift2 i (some a') (some b') h10
      cases haa
      cases hbb
      refine (hmem1 i m₀).mpr ?_
      rw [hm₀]
      exact (hZ i).mpr ⟨k', l', a', b', c'', (hmem1 _ _).mp h3, (hmem1 _ _).mp h4, hk1, hl1, hi1⟩
  · -- InjectiveOnA
    intro a b _ _ ja jb h1 h2 h3
    obtain ⟨n, hn, hja⟩ := (japp _ _).mp h1
    obtain ⟨n', hn', hjb⟩ := (japp _ _).mp h2
    rw [hn, hn']
    rw [hja, hjb] at h3
    exact h3
