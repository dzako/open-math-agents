import OMAReductions.R_Erdos101_erdos_101_R7_H2_R4_H2_R2
import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal

/-!
# Proof of Erdos101.erdos_101.R7.H2.R4.H2.R2.H1

Tripartite Triangle Removal Lemma on `A ∪ B ∪ D` using `SimpleGraph.triangle_removal`.
-/

open EuclideanGeometry
open scoped Classical Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R7_H2_R4_H2_R2.H1 := by
  intro ρ hρ
  let b := SimpleGraph.triangleRemovalBound (ρ / 9)
  have hb : 0 < b := SimpleGraph.triangleRemovalBound_pos (by positivity)
  let δ : ℝ := b * (3 * ρ) ^ 3
  have hδ : 0 < δ := by positivity
  refine ⟨δ, hδ, ?_⟩
  intro n A B D Q hAn hBn hDn hAB hAD hBD hQ1 hlin hQcard
  by_cases hn0 : n = 0
  · subst hn0; simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Nat.pos_of_ne_zero hn0)
  let V : Finset ℝ² := A ∪ B ∪ D
  -- Each F ∈ Q has a unique representative in A, B, D.
  have hQ_rep : ∀ F ∈ Q, ∃ a ∈ A, ∃ b ∈ B, ∃ d ∈ D, a ∈ F ∧ b ∈ F ∧ d ∈ F := by
    intro F hFQ
    obtain ⟨hA1, hB1, hD1⟩ := hQ1 F hFQ
    obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA1
    obtain ⟨b, hb'⟩ := Finset.card_eq_one.mp hB1
    obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hD1
    have ha' : a ∈ F ∩ A := by rw [ha]; simp
    have hb'' : b ∈ F ∩ B := by rw [hb']; simp
    have hd' : d ∈ F ∩ D := by rw [hd]; simp
    exact ⟨a, (Finset.mem_inter.mp ha').2, b, (Finset.mem_inter.mp hb'').2,
      d, (Finset.mem_inter.mp hd').2, (Finset.mem_inter.mp ha').1,
      (Finset.mem_inter.mp hb'').1, (Finset.mem_inter.mp hd').1⟩
  -- Bound Q.card ≤ A.card * B.card, Q.card ≤ A.card * D.card, Q.card ≤ B.card * D.card.
  have hQ_le_AB : Q.card ≤ A.card * B.card := by
    have hex : ∀ F ∈ Q, ∃ p : ℝ² × ℝ², p ∈ A ×ˢ B ∧ p.1 ∈ F ∧ p.2 ∈ F := by
      intro F hFQ
      obtain ⟨a, haA, b, hbB, _, _, haF, hbF, _⟩ := hQ_rep F hFQ
      exact ⟨(a, b), Finset.mem_product.mpr ⟨haA, hbB⟩, haF, hbF⟩
    let pick : Finset ℝ² → ℝ² × ℝ² := fun F =>
      if hFQ : F ∈ Q then Classical.choose (hex F hFQ) else (0, 0)
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn pick
    · intro F hF
      have hFQ := Finset.mem_coe.mp hF
      dsimp only [pick]; rw [dif_pos hFQ]
      exact Finset.mem_coe.mpr (Classical.choose_spec (hex F hFQ)).1
    · intro F₁ h1 F₂ h2 hEq
      have h1Q := Finset.mem_coe.mp h1
      have h2Q := Finset.mem_coe.mp h2
      dsimp only [pick] at hEq; rw [dif_pos h1Q, dif_pos h2Q] at hEq
      let p := Classical.choose (hex F₁ h1Q)
      have hs1 := Classical.choose_spec (hex F₁ h1Q)
      have hs2 := Classical.choose_spec (hex F₂ h2Q)
      have hp1A : p.1 ∈ A := (Finset.mem_product.mp hs1.1).1
      have hp2B : p.2 ∈ B := (Finset.mem_product.mp hs1.1).2
      have hne : p.1 ≠ p.2 := fun he => Finset.disjoint_left.mp hAB hp1A (he ▸ hp2B)
      have hp1F2 : p.1 ∈ F₂ := by dsimp only [p]; rw [hEq]; exact hs2.2.1
      have hp2F2 : p.2 ∈ F₂ := by dsimp only [p]; rw [hEq]; exact hs2.2.2
      exact hlin F₁ h1Q F₂ h2Q p.1 hs1.2.1 p.2 hs1.2.2 hne hp1F2 hp2F2
  have hQ_le_AD : Q.card ≤ A.card * D.card := by
    have hex : ∀ F ∈ Q, ∃ p : ℝ² × ℝ², p ∈ A ×ˢ D ∧ p.1 ∈ F ∧ p.2 ∈ F := by
      intro F hFQ
      obtain ⟨a, haA, _, _, d, hdD, haF, _, hdF⟩ := hQ_rep F hFQ
      exact ⟨(a, d), Finset.mem_product.mpr ⟨haA, hdD⟩, haF, hdF⟩
    let pick : Finset ℝ² → ℝ² × ℝ² := fun F =>
      if hFQ : F ∈ Q then Classical.choose (hex F hFQ) else (0, 0)
    rw [← Finset.card_product]
    apply Finset.card_le_card_of_injOn pick
    · intro F hF
      have hFQ := Finset.mem_coe.mp hF
      dsimp only [pick]; rw [dif_pos hFQ]
      exact Finset.mem_coe.mpr (Classical.choose_spec (hex F hFQ)).1
    · intro F₁ h1 F₂ h2 hEq
      have h1Q := Finset.mem_coe.mp h1
      have h2Q := Finset.mem_coe.mp h2
      dsimp only [pick] at hEq; rw [dif_pos h1Q, dif_pos h2Q] at hEq
      let p := Classical.choose (hex F₁ h1Q)
      have hs1 := Classical.choose_spec (hex F₁ h1Q)
      have hs2 := Classical.choose_spec (hex F₂ h2Q)
      have hp1A : p.1 ∈ A := (Finset.mem_product.mp hs1.1).1
      have hp2D : p.2 ∈ D := (Finset.mem_product.mp hs1.1).2
      have hne : p.1 ≠ p.2 := fun he => Finset.disjoint_left.mp hAD hp1A (he ▸ hp2D)
      have hp1F2 : p.1 ∈ F₂ := by dsimp only [p]; rw [hEq]; exact hs2.2.1
      have hp2F2 : p.2 ∈ F₂ := by dsimp only [p]; rw [hEq]; exact hs2.2.2
      exact hlin F₁ h1Q F₂ h2Q p.1 hs1.2.1 p.2 hs1.2.2 hne hp1F2 hp2F2
  -- Lower bound V.card ≥ 3 * ρ * n and upper bound V.card ≤ 3 * n.
  have hV_eq : V.card = A.card + B.card + D.card := by
    have hAB_D : Disjoint (A ∪ B) D := Finset.disjoint_union_left.mpr ⟨hAD, hBD⟩
    dsimp only [V]
    rw [Finset.card_union_of_disjoint hAB_D, Finset.card_union_of_disjoint hAB]
  have hV_le : (V.card : ℝ) ≤ 3 * (n : ℝ) := by
    have : V.card ≤ 3 * n := by omega
    exact_mod_cast this
  have hV_ge : 3 * ρ * (n : ℝ) ≤ (V.card : ℝ) := by
    have hA_le : (A.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hAn
    have hB_le : (B.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hBn
    have hD_le : (D.card : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hDn
    have hAB_R : (Q.card : ℝ) ≤ (A.card : ℝ) * (B.card : ℝ) := by exact_mod_cast hQ_le_AB
    have hAD_R : (Q.card : ℝ) ≤ (A.card : ℝ) * (D.card : ℝ) := by exact_mod_cast hQ_le_AD
    have hA_ge : ρ * (n : ℝ) ≤ (A.card : ℝ) := by nlinarith
    have hB_ge : ρ * (n : ℝ) ≤ (B.card : ℝ) := by nlinarith
    have hD_ge : ρ * (n : ℝ) ≤ (D.card : ℝ) := by nlinarith
    have hVR : (V.card : ℝ) = (A.card : ℝ) + (B.card : ℝ) + (D.card : ℝ) := by exact_mod_cast hV_eq
    linarith
  -- Tripartite graph G on V where edges only go between distinct parts A, B, D.
  let samePart (u v : ℝ²) : Prop :=
    (u ∈ A ∧ v ∈ A) ∨ (u ∈ B ∧ v ∈ B) ∨ (u ∈ D ∧ v ∈ D)
  let G : SimpleGraph {x // x ∈ V} :=
    { Adj := fun u v => ¬ samePart u.1 v.1 ∧ ∃ F ∈ Q, u.1 ∈ F ∧ v.1 ∈ F
      symm := ⟨fun _ _ ⟨hns, F, hFQ, hu, hv⟩ =>
        ⟨fun h => hns (by rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> tauto), F, hFQ, hv, hu⟩⟩
      loopless := ⟨fun u ⟨hns, _⟩ => hns (by
        have hu : u.1 ∈ A ∪ B ∪ D := u.2
        rcases Finset.mem_union.mp hu with hABu | hDu
        · rcases Finset.mem_union.mp hABu with hAu | hBu
          · exact Or.inl ⟨hAu, hAu⟩
          · exact Or.inr (Or.inl ⟨hBu, hBu⟩)
        · exact Or.inr (Or.inr ⟨hDu, hDu⟩))⟩ }
  -- Step 1: Lower bound #(G.cliqueFinset 3) ≥ b * V.card ^ 3 via triangle_removal.
  have hcliques_ge : b * (V.card : ℝ) ^ 3 ≤ ((G.cliqueFinset 3).card : ℝ) := by
    by_contra hlt
    push Not at hlt
    have hcard_eq : Fintype.card {x // x ∈ V} = V.card := Fintype.card_coe V
    have hlt' : ((G.cliqueFinset 3).card : ℝ) <
        SimpleGraph.triangleRemovalBound (ρ / 9) * (Fintype.card {x // x ∈ V} : ℝ) ^ 3 := by
      rw [hcard_eq]; exact hlt
    obtain ⟨G', hG'le, _, hdel, hfree⟩ := SimpleGraph.triangle_removal hlt'
    let delEdges : Finset (Sym2 {x // x ∈ V}) := G.edgeFinset \ G'.edgeFinset
    have hdel_card : (delEdges.card : ℝ) < ρ * (n : ℝ) ^ 2 := by
      have hsub : G'.edgeFinset ⊆ G.edgeFinset := SimpleGraph.edgeFinset_mono hG'le
      have hcard_sdiff : delEdges.card = G.edgeFinset.card - G'.edgeFinset.card :=
        Finset.card_sdiff_of_subset hsub
      have hle : G'.edgeFinset.card ≤ G.edgeFinset.card := Finset.card_le_card hsub
      have hcast : (delEdges.card : ℝ) = (G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) := by
        rw [hcard_sdiff, Nat.cast_sub hle]
      rw [hcast]
      rw [hcard_eq] at hdel
      have hdel' : (G.edgeFinset.card : ℝ) - (G'.edgeFinset.card : ℝ) < (ρ / 9) * (V.card : ℝ) ^ 2 := by
        exact_mod_cast hdel
      have hV2 : (V.card : ℝ) ^ 2 ≤ 9 * (n : ℝ) ^ 2 := by
        have h1 : (V.card : ℝ) ^ 2 ≤ (3 * (n : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hV_le 2
        linarith
      have hmul := mul_le_mul_of_nonneg_left hV2 (by positivity : 0 ≤ ρ / 9)
      linarith
    have hF_has_del : ∀ F ∈ Q, ∃ e ∈ delEdges, ∀ u ∈ e, u.1 ∈ F := by
      intro F hFQ
      by_contra hnone
      push Not at hnone
      obtain ⟨a, haA, b', hbB, d, hdD, haF, hbF, hdF⟩ := hQ_rep F hFQ
      let ua : {x // x ∈ V} := ⟨a, Finset.mem_union_left _ (Finset.mem_union_left _ haA)⟩
      let ub : {x // x ∈ V} := ⟨b', Finset.mem_union_left _ (Finset.mem_union_right _ hbB)⟩
      let ud : {x // x ∈ V} := ⟨d, Finset.mem_union_right _ hdD⟩
      have hab : ua ≠ ub := by intro h; have heq : a = b' := congrArg Subtype.val h; exact Finset.disjoint_left.mp hAB haA (heq.symm ▸ hbB)
      have had : ua ≠ ud := by intro h; have heq : a = d := congrArg Subtype.val h; exact Finset.disjoint_left.mp hAD haA (heq.symm ▸ hdD)
      have hbd : ub ≠ ud := by intro h; have heq : b' = d := congrArg Subtype.val h; exact Finset.disjoint_left.mp hBD hbB (heq.symm ▸ hdD)
      have hns_ab : ¬ samePart a b' := by
        rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Finset.disjoint_left.mp hAB h hbB
        · exact Finset.disjoint_left.mp hAB haA h
        · exact Finset.disjoint_left.mp hAD haA h
      have hns_ad : ¬ samePart a d := by
        rintro (⟨_, h⟩ | ⟨h, _⟩ | ⟨h, _⟩)
        · exact Finset.disjoint_left.mp hAD h hdD
        · exact Finset.disjoint_left.mp hAB haA h
        · exact Finset.disjoint_left.mp hAD haA h
      have hns_bd : ¬ samePart b' d := by
        rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨h, _⟩)
        · exact Finset.disjoint_left.mp hAB h hbB
        · exact Finset.disjoint_left.mp hBD h hdD
        · exact Finset.disjoint_left.mp hBD hbB h
      have hG'_edge : ∀ u v : {x // x ∈ V}, G.Adj u v → u.1 ∈ F → v.1 ∈ F → G'.Adj u v := by
        intro u v hadj huF hvF
        by_contra hnot
        have he_del : s(u, v) ∈ delEdges :=
          Finset.mem_sdiff.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hadj,
            fun hm => hnot (SimpleGraph.mem_edgeFinset.mp hm)⟩
        obtain ⟨w, hwe, hwF⟩ := hnone _ he_del
        simp only [Sym2.mem_iff] at hwe
        rcases hwe with rfl | rfl
        · exact hwF huF
        · exact hwF hvF
      have hclique : G'.IsNClique 3 ({ua, ub, ud} : Finset {x // x ∈ V}) := by
        refine ⟨?_, ?_⟩
        · intro u hu v hv huv
          simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton] at hu hv
          rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl
          · exact absurd rfl huv
          · exact hG'_edge ua ub ⟨hns_ab, F, hFQ, haF, hbF⟩ haF hbF
          · exact hG'_edge ua ud ⟨hns_ad, F, hFQ, haF, hdF⟩ haF hdF
          · exact (hG'_edge ua ub ⟨hns_ab, F, hFQ, haF, hbF⟩ haF hbF).symm
          · exact absurd rfl huv
          · exact hG'_edge ub ud ⟨hns_bd, F, hFQ, hbF, hdF⟩ hbF hdF
          · exact (hG'_edge ua ud ⟨hns_ad, F, hFQ, haF, hdF⟩ haF hdF).symm
          · exact (hG'_edge ub ud ⟨hns_bd, F, hFQ, hbF, hdF⟩ hbF hdF).symm
          · exact absurd rfl huv
        · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · intro h; simp only [Finset.mem_singleton] at h; exact hbd h
          · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h1 | h2; exact hab h1; exact had h2
      exact hfree _ hclique
    have hQ_le_del : Q.card ≤ delEdges.card := by
      have hQpos : 0 < Q.card := by
        have : (0 : ℝ) < (Q.card : ℝ) := by nlinarith
        exact_mod_cast this
      obtain ⟨F₀, hF₀⟩ := Finset.card_pos.mp hQpos
      obtain ⟨e₀, _, _⟩ := hF_has_del F₀ hF₀
      let pick : Finset ℝ² → Sym2 {x // x ∈ V} := fun F =>
        if hFQ : F ∈ Q then Classical.choose (hF_has_del F hFQ) else e₀
      apply Finset.card_le_card_of_injOn pick
      · intro F hF
        have hFQ := Finset.mem_coe.mp hF
        dsimp only [pick]; rw [dif_pos hFQ]
        exact Finset.mem_coe.mpr (Classical.choose_spec (hF_has_del F hFQ)).1
      · intro F₁ h1 F₂ h2 hEq
        have h1Q := Finset.mem_coe.mp h1
        have h2Q := Finset.mem_coe.mp h2
        dsimp only [pick] at hEq; rw [dif_pos h1Q, dif_pos h2Q] at hEq
        have he1 := Classical.choose_spec (hF_has_del F₁ h1Q)
        have he2 := Classical.choose_spec (hF_has_del F₂ h2Q)
        obtain ⟨u, v, heuv'⟩ : ∃ u v, s(u, v) = Classical.choose (hF_has_del F₁ h1Q) := by
          generalize Classical.choose (hF_has_del F₁ h1Q) = e; induction e using Sym2.ind with | _ a b => exact ⟨a, b, rfl⟩
        rw [← heuv'] at he1 hEq
        have heG : G.Adj u v := SimpleGraph.mem_edgeFinset.mp (Finset.mem_sdiff.mp he1.1).1
        have huv_ne : u.1 ≠ v.1 := fun h => heG.ne (Subtype.ext h)
        have hu1 : u.1 ∈ F₁ := he1.2 u (Sym2.mem_mk_left u v)
        have hv1 : v.1 ∈ F₁ := he1.2 v (Sym2.mem_mk_right u v)
        have hu2 : u.1 ∈ F₂ := by rw [← hEq] at he2; exact he2.2 u (Sym2.mem_mk_left u v)
        have hv2 : v.1 ∈ F₂ := by rw [← hEq] at he2; exact he2.2 v (Sym2.mem_mk_right u v)
        exact hlin F₁ h1Q F₂ h2Q u.1 hu1 v.1 hv1 huv_ne hu2 hv2
    have hQ_le_delR : (Q.card : ℝ) ≤ (delEdges.card : ℝ) := Nat.cast_le.mpr hQ_le_del
    linarith
  -- Step 2: Every 3-clique in G has one vertex in A, one in B, one in D, hence injects into Target.
  let Target := (A ×ˢ (B ×ˢ D)).filter (fun t =>
      (∃ F ∈ Q, t.1 ∈ F ∧ t.2.1 ∈ F) ∧
      (∃ F ∈ Q, t.2.1 ∈ F ∧ t.2.2 ∈ F) ∧
      (∃ F ∈ Q, t.2.2 ∈ F ∧ t.1 ∈ F))
  have htri_le : (G.cliqueFinset 3).card ≤ Target.card := by
    have hex : ∀ t ∈ G.cliqueFinset 3, ∃ p : ℝ² × (ℝ² × ℝ²),
        p ∈ Target ∧ t.image Subtype.val = {p.1, p.2.1, p.2.2} := by
      intro t ht
      have hcl := SimpleGraph.mem_cliqueFinset_iff.mp ht
      obtain ⟨u, v, w, huv, huw, hvw, rfl⟩ := Finset.card_eq_three.mp hcl.2
      have hadj_uv : G.Adj u v := hcl.1 (by simp) (by simp) huv
      have hadj_vw : G.Adj v w := hcl.1 (by simp) (by simp) hvw
      have hadj_wu : G.Adj w u := hcl.1 (by simp) (by simp) huw.symm
      have hpart : ∀ x : {z // z ∈ V}, x.1 ∈ A ∨ x.1 ∈ B ∨ x.1 ∈ D := fun x => by
        rcases Finset.mem_union.mp x.2 with hABx | hDx
        · rcases Finset.mem_union.mp hABx with hAx | hBx
          · exact Or.inl hAx
          · exact Or.inr (Or.inl hBx)
        · exact Or.inr (Or.inr hDx)
      have mk_res : ∀ (a b' d : {z // z ∈ V}),
          a.1 ∈ A → b'.1 ∈ B → d.1 ∈ D →
          G.Adj a b' → G.Adj b' d → G.Adj d a →
          ({u, v, w} : Finset {z // z ∈ V}).image Subtype.val = {a.1, b'.1, d.1} →
          ∃ p : ℝ² × (ℝ² × ℝ²), p ∈ Target ∧ ({u, v, w} : Finset {z // z ∈ V}).image Subtype.val = {p.1, p.2.1, p.2.2} := by
        intro a b' d ha hb' hd h1 h2 h3 himg
        exact ⟨(a.1, b'.1, d.1), Finset.mem_filter.mpr
          ⟨Finset.mem_product.mpr ⟨ha, Finset.mem_product.mpr ⟨hb', hd⟩⟩, h1.2, h2.2, h3.2⟩, himg⟩
      have hmem_part : ∀ S_part : Finset ℝ², S_part = A ∨ S_part = B ∨ S_part = D →
          (∀ x ∈ ({u, v, w} : Finset {z // z ∈ V}), ∀ y ∈ ({u, v, w} : Finset {z // z ∈ V}),
            x.1 ∈ S_part → y.1 ∈ S_part → x = y) := by
        intro S_part hS x hx y hy hxS hyS
        by_contra hxy
        have hadj := hcl.1 hx hy hxy
        rcases hS with rfl | rfl | rfl
        · exact hadj.1 (Or.inl ⟨hxS, hyS⟩)
        · exact hadj.1 (Or.inr (Or.inl ⟨hxS, hyS⟩))
        · exact hadj.1 (Or.inr (Or.inr ⟨hxS, hyS⟩))
      have hcard_part : ∀ S_part : Finset ℝ², S_part = A ∨ S_part = B ∨ S_part = D →
          (({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ S_part)).card ≤ 1 := by
        intro S_part hS
        rw [Finset.card_le_one]
        intro x hx y hy
        exact hmem_part S_part hS x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1
          (Finset.mem_filter.mp hx).2 (Finset.mem_filter.mp hy).2
      have hsum3 : (({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ A)).card +
          (({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ B)).card +
          (({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ D)).card = 3 := by
        have hdisjAB : Disjoint (({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ A))
            (({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ B)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          exact Finset.disjoint_left.mp hAB (Finset.mem_filter.mp hx1).2 (Finset.mem_filter.mp hx2).2
        have hdisjABD : Disjoint (({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ A) ∪
            ({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ B))
            (({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ D)) := by
          rw [Finset.disjoint_left]; intro x hx1 hx2
          rcases Finset.mem_union.mp hx1 with hA | hB
          · exact Finset.disjoint_left.mp hAD (Finset.mem_filter.mp hA).2 (Finset.mem_filter.mp hx2).2
          · exact Finset.disjoint_left.mp hBD (Finset.mem_filter.mp hB).2 (Finset.mem_filter.mp hx2).2
        have hunion : ({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ A) ∪
            ({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ B) ∪
            ({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ D) = {u, v, w} := by
          ext x; simp only [Finset.mem_union, Finset.mem_filter]
          constructor
          · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
          · intro h; rcases hpart x with hxA | hxB | hxD
            · exact Or.inl (Or.inl ⟨h, hxA⟩)
            · exact Or.inl (Or.inr ⟨h, hxB⟩)
            · exact Or.inr ⟨h, hxD⟩
        rw [← Finset.card_union_of_disjoint hdisjAB, ← Finset.card_union_of_disjoint hdisjABD, hunion]
        exact hcl.2
      have hA1 : (({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ A)).card = 1 := by
        have := hcard_part A (Or.inl rfl); have := hcard_part B (Or.inr (Or.inl rfl)); have := hcard_part D (Or.inr (Or.inr rfl)); omega
      have hB1 : (({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ B)).card = 1 := by
        have := hcard_part A (Or.inl rfl); have := hcard_part B (Or.inr (Or.inl rfl)); have := hcard_part D (Or.inr (Or.inr rfl)); omega
      have hD1 : (({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ D)).card = 1 := by
        have := hcard_part A (Or.inl rfl); have := hcard_part B (Or.inr (Or.inl rfl)); have := hcard_part D (Or.inr (Or.inr rfl)); omega
      obtain ⟨a, ha⟩ := Finset.card_eq_one.mp hA1
      obtain ⟨b', hb'⟩ := Finset.card_eq_one.mp hB1
      obtain ⟨d, hd⟩ := Finset.card_eq_one.mp hD1
      have ha_m : a ∈ ({u, v, w} : Finset {z // z ∈ V}) ∧ a.1 ∈ A :=
        Finset.mem_filter.mp (show a ∈ ({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ A) by rw [ha]; simp)
      have hb_m : b' ∈ ({u, v, w} : Finset {z // z ∈ V}) ∧ b'.1 ∈ B :=
        Finset.mem_filter.mp (show b' ∈ ({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ B) by rw [hb']; simp)
      have hd_m : d ∈ ({u, v, w} : Finset {z // z ∈ V}) ∧ d.1 ∈ D :=
        Finset.mem_filter.mp (show d ∈ ({u, v, w} : Finset {z // z ∈ V}).filter (fun x => x.1 ∈ D) by rw [hd]; simp)
      have hab : a ≠ b' := fun h => Finset.disjoint_left.mp hAB ha_m.2 (h ▸ hb_m.2)
      have hbd : b' ≠ d := fun h => Finset.disjoint_left.mp hBD hb_m.2 (h ▸ hd_m.2)
      have hda : d ≠ a := fun h => Finset.disjoint_left.mp hAD ha_m.2 (h ▸ hd_m.2)
      have hset_eq : ({u, v, w} : Finset {z // z ∈ V}) = {a, b', d} := by
        apply Finset.eq_of_subset_of_card_le
        · intro x hx
          rcases hpart x with hxA | hxB | hxD
          · have : x ∈ ({a} : Finset {z // z ∈ V}) := by rw [← ha]; exact Finset.mem_filter.mpr ⟨hx, hxA⟩
            simp only [Finset.mem_singleton] at this; simp [this]
          · have : x ∈ ({b'} : Finset {z // z ∈ V}) := by rw [← hb']; exact Finset.mem_filter.mpr ⟨hx, hxB⟩
            simp only [Finset.mem_singleton] at this; simp [this]
          · have : x ∈ ({d} : Finset {z // z ∈ V}) := by rw [← hd]; exact Finset.mem_filter.mpr ⟨hx, hxD⟩
            simp only [Finset.mem_singleton] at this; simp [this]
        · rw [hcl.2, Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
          · intro h; simp only [Finset.mem_singleton] at h; exact hbd h
          · intro h; simp only [Finset.mem_insert, Finset.mem_singleton] at h
            rcases h with h1 | h2; exact hab h1; exact hda h2.symm
      exact mk_res a b' d ha_m.2 hb_m.2 hd_m.2 (hcl.1 ha_m.1 hb_m.1 hab) (hcl.1 hb_m.1 hd_m.1 hbd)
        (hcl.1 hd_m.1 ha_m.1 hda) (by rw [hset_eq]; simp)
    let pickT : Finset {x // x ∈ V} → ℝ² × (ℝ² × ℝ²) := fun t =>
      if ht : t ∈ G.cliqueFinset 3 then Classical.choose (hex t ht) else (0, 0, 0)
    apply Finset.card_le_card_of_injOn pickT
    · intro t ht
      have ht' := Finset.mem_coe.mp ht
      dsimp only [pickT]; rw [dif_pos ht']
      exact Finset.mem_coe.mpr (Classical.choose_spec (hex t ht')).1
    · intro t₁ h1 t₂ h2 hEq
      have h1' := Finset.mem_coe.mp h1
      have h2' := Finset.mem_coe.mp h2
      dsimp only [pickT] at hEq; rw [dif_pos h1', dif_pos h2'] at hEq
      have hs1 := (Classical.choose_spec (hex t₁ h1')).2
      have hs2 := (Classical.choose_spec (hex t₂ h2')).2
      rw [← hEq] at hs2
      have himg_eq : t₁.image Subtype.val = t₂.image Subtype.val := hs1.trans hs2.symm
      ext u
      constructor
      · intro hu
        have hmem : u.1 ∈ t₂.image Subtype.val := by rw [← himg_eq]; exact Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
        have : v = u := Subtype.ext hvu; rwa [← this]
      · intro hu
        have hmem : u.1 ∈ t₁.image Subtype.val := by rw [himg_eq]; exact Finset.mem_image_of_mem _ hu
        rcases Finset.mem_image.mp hmem with ⟨v, hv, hvu⟩
        have : v = u := Subtype.ext hvu; rwa [← this]
  have htri_R : ((G.cliqueFinset 3).card : ℝ) ≤ (Target.card : ℝ) := Nat.cast_le.mpr htri_le
  have hV3 : (3 * ρ * (n : ℝ)) ^ 3 ≤ (V.card : ℝ) ^ 3 :=
    pow_le_pow_left₀ (by positivity) hV_ge 3
  have hδ_eq : δ * (n : ℝ) ^ 3 = b * (3 * ρ * (n : ℝ)) ^ 3 := by dsimp only [δ]; ring
  change δ * (n : ℝ) ^ 3 ≤ (Target.card : ℝ)
  rw [hδ_eq]
  have hstep : b * (3 * ρ * (n : ℝ)) ^ 3 ≤ b * (V.card : ℝ) ^ 3 :=
    mul_le_mul_of_nonneg_left hV3 hb.le
  linarith
