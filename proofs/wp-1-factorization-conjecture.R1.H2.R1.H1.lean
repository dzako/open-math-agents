import OMAReductions.R_wp_1_factorization_conjecture_R1_H2_R1

-- Step wp-1-factorization-conjecture.R1.H2.R1.H1: Konig's line-coloring theorem for k-regular bipartite graphs
-- Proved via Hall's Marriage Theorem (`Finset.all_card_le_biUnion_card_iff_exists_injective`).
-- Credit: @PhantasticUniverse

namespace Wp1FactorizationH2R1H1

open SimpleGraph

private lemma regular_bipartite_edge_coloring {V : Type*} [Fintype V] [DecidableEq V]
    (col : V → Fin 2) :
    ∀ (k : ℕ) (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ u v, G.Adj u v → col u ≠ col v) →
      G.IsRegularOfDegree k →
      Nonempty (G.lineGraph.Coloring (Fin k)) := by
  intro k
  induction k with
  | zero =>
    intro G _ _ hreg
    refine ⟨SimpleGraph.Coloring.mk (fun e => ?_) ?_⟩
    · exfalso
      obtain ⟨e_val, he⟩ := e
      refine Sym2.ind (fun u v h => ?_) e_val he
      have hdeg := hreg u
      have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr h
      have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hmem⟩
      rw [SimpleGraph.degree] at hdeg
      omega
    · intro e₁ e₂ _
      exfalso
      obtain ⟨e_val, he⟩ := e₁
      refine Sym2.ind (fun u v h => ?_) e_val he
      have hdeg := hreg u
      have hmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr h
      have hpos : 0 < (G.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hmem⟩
      rw [SimpleGraph.degree] at hdeg
      omega
  | succ k ih =>
    classical
    intro G _ hbip hreg
    let A : Finset V := Finset.univ.filter (fun v => col v = 0)
    let B : Finset V := Finset.univ.filter (fun v => col v = 1)
    have hAB_mem : ∀ v : V, v ∈ A ∨ v ∈ B := fun v => by
      simp only [A, B, Finset.mem_filter, Finset.mem_univ, true_and]
      have h01 : ∀ z : Fin 2, z = 0 ∨ z = 1 := by decide
      exact h01 (col v)
    have hAB_disj : Disjoint A B := Finset.disjoint_filter.mpr fun v _ h0 h1 => by
      rw [h0] at h1; exact absurd h1 (by decide)
    have hneigh_B : ∀ a ∈ A, ∀ b ∈ G.neighborFinset a, b ∈ B := by
      intro a ha b hb
      have h0 : col a = 0 := (Finset.mem_filter.mp ha).2
      have hadj : G.Adj a b := (G.mem_neighborFinset a b).mp hb
      have hne := hbip a b hadj
      rcases hAB_mem b with hbA | hbB
      · have h0' : col b = 0 := (Finset.mem_filter.mp hbA).2
        exact absurd (h0.trans h0'.symm) hne
      · exact hbB
    have hneigh_A : ∀ b ∈ B, ∀ a ∈ G.neighborFinset b, a ∈ A := by
      intro b hb a ha
      have h1 : col b = 1 := (Finset.mem_filter.mp hb).2
      have hadj : G.Adj b a := (G.mem_neighborFinset b a).mp ha
      have hne := hbip b a hadj
      rcases hAB_mem a with haA | haB
      · exact haA
      · have h1' : col a = 1 := (Finset.mem_filter.mp haB).2
        exact absurd (h1.trans h1'.symm) hne
    -- Double-counting edges between `S ⊆ A` and `S.biUnion G.neighborFinset`
    have hhall_cond : ∀ S : Finset {a : V // a ∈ A},
        S.card ≤ (S.biUnion (fun a => G.neighborFinset a.1)).card := by
      intro S
      let N := S.biUnion (fun a => G.neighborFinset a.1)
      have h1 : S.card * (k + 1) =
          ∑ a ∈ S, ∑ b ∈ N, (if G.Adj a.1 b then 1 else 0) := by
        have hrow : ∀ a ∈ S, ∑ b ∈ N, (if G.Adj a.1 b then 1 else 0) = k + 1 := by
          intro a ha
          rw [← Finset.card_filter]
          have heq : N.filter (fun b => G.Adj a.1 b) = G.neighborFinset a.1 := by
            ext b
            simp only [Finset.mem_filter, mem_neighborFinset, and_iff_right_iff_imp]
            intro hadj
            exact Finset.mem_biUnion.mpr ⟨a, ha, (G.mem_neighborFinset a.1 b).mpr hadj⟩
          rw [heq]
          exact hreg a.1
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
      have h2 : ∑ b ∈ N, ∑ a ∈ S, (if G.Adj a.1 b then 1 else 0) ≤ N.card * (k + 1) := by
        calc ∑ b ∈ N, ∑ a ∈ S, (if G.Adj a.1 b then 1 else 0)
            ≤ ∑ _b ∈ N, (k + 1) := by
              refine Finset.sum_le_sum fun b _ => ?_
              rw [← Finset.card_filter]
              have hinj : (S.filter (fun a => G.Adj a.1 b)).card ≤ (G.neighborFinset b).card := by
                refine Finset.card_le_card_of_injOn (fun a => a.1) ?_ ?_
                · intro a ha
                  simp only [Finset.mem_coe, Finset.mem_filter] at ha
                  exact Finset.mem_coe.mpr ((G.mem_neighborFinset b a.1).mpr ha.2.symm)
                · intro a₁ _ a₂ _ h; exact Subtype.ext h
              exact le_trans hinj (le_of_eq (hreg b))
          _ = N.card * (k + 1) := by rw [Finset.sum_const, smul_eq_mul]
      rw [Finset.sum_comm] at h1
      have hle : S.card * (k + 1) ≤ N.card * (k + 1) := h1.le.trans h2
      exact Nat.le_of_mul_le_mul_right hle (Nat.succ_pos k)
    obtain ⟨m, hm_inj, hm_mem⟩ :=
      (Finset.all_card_le_biUnion_card_iff_exists_injective (fun a : {a : V // a ∈ A} => G.neighborFinset a.1)).mp
        hhall_cond
    -- Also `A.card = B.card` by double-counting edges between `A` and `B`
    have hAB_card : A.card = B.card := by
      have hA : A.card * (k + 1) = ∑ a ∈ A, ∑ b ∈ B, (if G.Adj a b then 1 else 0) := by
        have hrow : ∀ a ∈ A, ∑ b ∈ B, (if G.Adj a b then 1 else 0) = k + 1 := by
          intro a ha
          rw [← Finset.card_filter]
          have heq : B.filter (fun b => G.Adj a b) = G.neighborFinset a := by
            ext b; simp only [Finset.mem_filter, mem_neighborFinset, and_iff_right_iff_imp]
            intro hadj; exact hneigh_B a ha b ((G.mem_neighborFinset a b).mpr hadj)
          rw [heq]; exact hreg a
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
      have hB : B.card * (k + 1) = ∑ b ∈ B, ∑ a ∈ A, (if G.Adj a b then 1 else 0) := by
        have hrow : ∀ b ∈ B, ∑ a ∈ A, (if G.Adj a b then 1 else 0) = k + 1 := by
          intro b hb
          rw [← Finset.card_filter]
          have heq : A.filter (fun a => G.Adj a b) = G.neighborFinset b := by
            ext a; simp only [Finset.mem_filter, mem_neighborFinset]
            exact ⟨fun h => h.2.symm, fun h => ⟨hneigh_A b hb a ((G.mem_neighborFinset b a).mpr h), h.symm⟩⟩
          rw [heq]; exact hreg b
        rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
      rw [Finset.sum_comm] at hA
      exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos k) (hA.trans hB.symm)
    -- So `m` is a bijection `{a // a ∈ A} → {b // b ∈ B}`!
    let mB : {a : V // a ∈ A} → {b : V // b ∈ B} := fun a => ⟨m a, hneigh_B a.1 a.2 (m a) (hm_mem a)⟩
    have hmB_inj : Function.Injective mB := fun a₁ a₂ h => hm_inj (congrArg Subtype.val h)
    have hmB_bij : Function.Bijective mB :=
      (Fintype.bijective_iff_injective_and_card mB).mpr
        ⟨hmB_inj, by rw [Fintype.card_coe, Fintype.card_coe, hAB_card]⟩
    -- Define the matching `M` and residual graph `G' = G \ M`
    let inM (u v : V) : Prop :=
      (∃ a : {a : V // a ∈ A}, u = a.1 ∧ v = m a) ∨ (∃ a : {a : V // a ∈ A}, v = a.1 ∧ u = m a)
    let G' : SimpleGraph V :=
      { Adj := fun u v => G.Adj u v ∧ ¬ inM u v
        symm := ⟨fun u v ⟨h1, h2⟩ => ⟨h1.symm, fun h => h2 (by rcases h with h | h <;> [exact Or.inr h; exact Or.inl h])⟩⟩
        loopless := ⟨fun u ⟨h, _⟩ => G.loopless.irrefl u h⟩ }
    have hG'_bip : ∀ u v, G'.Adj u v → col u ≠ col v := fun u v h => hbip u v h.1
    have hG'_reg : G'.IsRegularOfDegree k := by
      intro v
      rcases hAB_mem v with hvA | hvB
      · let a : {a : V // a ∈ A} := ⟨v, hvA⟩
        have hmem_v : m a ∈ G.neighborFinset v := hm_mem a
        have heq : G'.neighborFinset v = (G.neighborFinset v).erase (m a) := by
          ext w
          simp only [mem_neighborFinset, Finset.mem_erase, G', inM]
          constructor
          · rintro ⟨hadj, hnotM⟩
            refine ⟨?_, hadj⟩
            rintro rfl
            exact hnotM (Or.inl ⟨a, rfl, rfl⟩)
          · rintro ⟨hne, hadj⟩
            refine ⟨hadj, ?_⟩
            rintro (⟨a', h1, h2⟩ | ⟨a', h1, h2⟩)
            · have : a' = a := Subtype.ext h1.symm
              subst this; exact hne h2
            · have hmB' : m a' ∈ B := hneigh_B a'.1 a'.2 (m a') (hm_mem a')
              rw [← h2] at hmB'
              exact Finset.disjoint_left.mp hAB_disj hvA hmB'
        rw [SimpleGraph.degree, heq, Finset.card_erase_of_mem hmem_v]
        have := hreg v; rw [SimpleGraph.degree] at this; omega
      · obtain ⟨a, ha⟩ := hmB_bij.2 ⟨v, hvB⟩
        have hma : m a = v := congrArg Subtype.val ha
        have hmem_v : a.1 ∈ G.neighborFinset v := (G.mem_neighborFinset v a.1).mpr (by rw [← hma]; exact ((G.mem_neighborFinset a.1 (m a)).mp (hm_mem a)).symm)
        have heq : G'.neighborFinset v = (G.neighborFinset v).erase a.1 := by
          ext w
          simp only [mem_neighborFinset, Finset.mem_erase, G', inM]
          constructor
          · rintro ⟨hadj, hnotM⟩
            refine ⟨?_, hadj⟩
            rintro rfl
            exact hnotM (Or.inr ⟨a, rfl, hma.symm⟩)
          · rintro ⟨hne, hadj⟩
            refine ⟨hadj, ?_⟩
            rintro (⟨a', h1, h2⟩ | ⟨a', h1, h2⟩)
            · have haA : a'.1 ∈ A := a'.2
              rw [← h1] at haA
              exact Finset.disjoint_left.mp hAB_disj haA hvB
            · have : m a' = m a := h2.symm.trans hma.symm
              have : a' = a := hm_inj this
              subst this; exact hne h1
        rw [SimpleGraph.degree, heq, Finset.card_erase_of_mem hmem_v]
        have := hreg v; rw [SimpleGraph.degree] at this; omega
    obtain ⟨c'⟩ := ih G' hG'_bip hG'_reg
    -- Combine `c'` on `G'` with color `k` on `M`!
    let colorFn : G.edgeSet → Fin (k + 1) := fun e =>
      if h : e.1 ∈ G'.edgeSet then
        ⟨(c' ⟨e.1, h⟩).1, Nat.lt_succ_of_lt (c' ⟨e.1, h⟩).2⟩
      else ⟨k, Nat.lt_succ_self k⟩
    refine ⟨SimpleGraph.Coloring.mk colorFn ?_⟩
    intro e₁ e₂ hadj
    simp only [colorFn]
    by_cases h1 : e₁.1 ∈ G'.edgeSet <;> by_cases h2 : e₂.1 ∈ G'.edgeSet
    · simp only [h1, h2, ↓reduceDIte]
      have hadj' : G'.lineGraph.Adj ⟨e₁.1, h1⟩ ⟨e₂.1, h2⟩ :=
        ⟨fun h => hadj.1 (Subtype.ext (Subtype.mk.inj h)), hadj.2⟩
      have hne := c'.valid hadj'
      intro heq
      exact hne (Fin.ext (by simpa using congrArg Fin.val heq))
    · simp only [h1, h2, ↓reduceDIte]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have := (c' ⟨e₁.1, h1⟩).2; omega
    · simp only [h1, h2, ↓reduceDIte]
      intro heq
      have hval := congrArg Fin.val heq
      dsimp only at hval
      have := (c' ⟨e₂.1, h2⟩).2; omega
    · -- Both `e₁` and `e₂` are in `M`: impossible to share a vertex and be distinct!
      exfalso
      obtain ⟨hne_e, w, hw1, hw2⟩ := hadj
      have hM_edge : ∀ e : G.edgeSet, e.1 ∉ G'.edgeSet → ∃ a : {a : V // a ∈ A}, e.1 = s(a.1, m a) := by
        intro ⟨ev, hev⟩ hnot
        refine Sym2.ind (fun u v h => ?_) ev hev hnot
        intro hnot
        have hM : inM u v := by
          by_contra hnM; exact hnot ⟨h, hnM⟩
        rcases hM with ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩
        · exact ⟨a, rfl⟩
        · exact ⟨a, Sym2.eq_swap⟩
      obtain ⟨a₁, ha₁⟩ := hM_edge e₁ h1
      obtain ⟨a₂, ha₂⟩ := hM_edge e₂ h2
      simp only [ha₁, SetLike.mem_coe, Sym2.mem_iff] at hw1
      simp only [ha₂, SetLike.mem_coe, Sym2.mem_iff] at hw2
      have ha_eq : a₁ = a₂ := by
        rcases hw1 with rfl | rfl <;> rcases hw2 with h | h
        · exact Subtype.ext h
        · exfalso
          have hmB' : m a₂ ∈ B := hneigh_B a₂.1 a₂.2 (m a₂) (hm_mem a₂)
          rw [← h] at hmB'
          exact Finset.disjoint_left.mp hAB_disj a₁.2 hmB'
        · exfalso
          have hmB' : m a₁ ∈ B := hneigh_B a₁.1 a₁.2 (m a₁) (hm_mem a₁)
          rw [h] at hmB'
          exact Finset.disjoint_left.mp hAB_disj a₂.2 hmB'
        · exact hm_inj h
      apply hne_e
      exact Subtype.ext (by rw [ha₁, ha₂, ha_eq])

private theorem solve_H1 : OMA.R_wp_1_factorization_conjecture_R1_H2_R1.H1 := by
  intro n k _ _ _ _ _ G _ hreg _ hcol
  obtain ⟨c⟩ := hcol
  exact regular_bipartite_edge_coloring c k G (fun u v h => c.valid h) hreg

end Wp1FactorizationH2R1H1

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R1_H2_R1.H1 :=
  Wp1FactorizationH2R1H1.solve_H1
