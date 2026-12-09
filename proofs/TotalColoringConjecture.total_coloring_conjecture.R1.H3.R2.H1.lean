import OMAReductions.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2
import Mathlib

-- Step TotalColoringConjecture.total_coloring_conjecture.R1.H3.R2.H1
-- Credit: @YevhenDiachenko0
-- Proof: take a (D+2)-total colouring of G with the edges at v deleted. Each neighbour u of v sees at
-- most D colours (its own and those of its other edges), so the edges at v (at most two) get distinct
-- free colours greedily; then v gets a colour avoiding its at most two neighbours and two edges.

namespace OMA.P_TotalColoringR1H3R2H1

open SimpleGraph

lemma exists_avoid {n : ℕ} (S : Finset (Fin n)) (h : S.card < n) : ∃ x, x ∉ S := by
  by_contra hc
  push_neg at hc
  have h1 : (Finset.univ : Finset (Fin n)) ⊆ S := fun x _ => hc x
  have h2 := Finset.card_le_card h1
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  omega

lemma totalColorable_mono {V : Type} (G : SimpleGraph V) {n m : ℕ} (h : G.TotalColorable n)
    (hnm : n ≤ m) : G.TotalColorable m := by
  obtain ⟨c, h1, h2, h3⟩ := h
  exact ⟨fun z => Fin.castLE hnm (c z),
    fun u w huw heq => h1 u w huw (Fin.castLE_injective hnm heq),
    fun e f hef hs heq => h2 e f hef hs (Fin.castLE_injective hnm heq),
    fun w e hw heq => h3 w e hw (Fin.castLE_injective hnm heq)⟩

theorem h1 : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2.H1 := by
  intro V _ _ G _ D v hD hmax hpos hdeg hG'
  classical
  have hcol : (G.deleteIncidenceSet v).TotalColorable (D + 2) := by
    have hne : (G.deleteIncidenceSet v).TotalColorable
        (Fintype.card V + Fintype.card (G.deleteIncidenceSet v).edgeSet) :=
      (G.deleteIncidenceSet v).totalColorable_card_add_card
    have hmem := Nat.sInf_mem (s := {n | (G.deleteIncidenceSet v).TotalColorable n}) ⟨_, hne⟩
    exact totalColorable_mono _ hmem hG'
  obtain ⟨c', hc1, hc2, hc3⟩ := hcol
  have hD2 : 0 < D + 2 := by omega
  let c'' : Sym2 V → Fin (D + 2) := fun e =>
    if h : e ∈ (G.deleteIncidenceSet v).edgeSet then c' (Sum.inr ⟨e, h⟩) else ⟨0, hD2⟩
  have hc''_def : ∀ e (h : e ∈ (G.deleteIncidenceSet v).edgeSet),
      c'' e = c' (Sum.inr ⟨e, h⟩) := fun e h => dif_pos h
  have hG'edge : ∀ e : Sym2 V, e ∈ G.edgeSet → v ∉ e →
      e ∈ (G.deleteIncidenceSet v).edgeSet := by
    intro e he hv
    rw [edgeSet_deleteIncidenceSet]
    exact ⟨he, fun h => hv h.2⟩
  obtain ⟨A, hA⟩ : ∃ A : V → Finset (Fin (D + 2)), A = fun u =>
      insert (c' (Sum.inl u)) (((G.neighborFinset u).erase v).image (fun w => c'' s(u, w))) :=
    ⟨_, rfl⟩
  have hA_card : ∀ u, G.Adj v u → (A u).card ≤ D := by
    intro u hu
    have hvu : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).2 hu.symm
    have hdu : 0 < G.degree u := by
      rw [← card_neighborFinset_eq_degree]; exact Finset.card_pos.2 ⟨v, hvu⟩
    rw [hA]
    calc (insert (c' (Sum.inl u))
          (((G.neighborFinset u).erase v).image (fun w => c'' s(u, w)))).card
        ≤ (((G.neighborFinset u).erase v).image (fun w => c'' s(u, w))).card + 1 :=
          Finset.card_insert_le _ _
      _ ≤ ((G.neighborFinset u).erase v).card + 1 := by
          have := Finset.card_image_le (s := (G.neighborFinset u).erase v)
            (f := fun w => c'' s(u, w))
          omega
      _ = G.degree u := by
          rw [Finset.card_erase_of_mem hvu, card_neighborFinset_eq_degree]
          omega
      _ ≤ D := (G.degree_le_maxDegree u).trans hmax
  have hA_edge : ∀ u (f : Sym2 V), u ≠ v → f ∈ G.edgeSet → v ∉ f → u ∈ f → c'' f ∈ A u := by
    intro u f huv hf hvf huf
    obtain ⟨w, rfl⟩ := Sym2.mem_iff_exists.1 huf
    have hadj : G.Adj u w := hf
    have hwv : w ≠ v := fun h => hvf (h ▸ Sym2.mem_mk_right u w)
    rw [hA]
    apply Finset.mem_insert_of_mem
    exact Finset.mem_image.2 ⟨w, Finset.mem_erase.2 ⟨hwv, (G.mem_neighborFinset u w).2 hadj⟩, rfl⟩
  have hA_self : ∀ u, c' (Sum.inl u) ∈ A u := fun u => by
    rw [hA]; exact Finset.mem_insert_self _ _
  obtain ⟨u1, hu1⟩ := Finset.card_pos.1
    (by rwa [card_neighborFinset_eq_degree] : 0 < (G.neighborFinset v).card)
  have hvu1 : G.Adj v u1 := (G.mem_neighborFinset v u1).1 hu1
  have hu1v : u1 ≠ v := (G.ne_of_adj hvu1).symm
  obtain ⟨N', hN'⟩ : ∃ N' : Finset V, N' = (G.neighborFinset v).erase u1 := ⟨_, rfl⟩
  have hN'card : N'.card ≤ 1 := by
    rw [hN', Finset.card_erase_of_mem hu1, card_neighborFinset_eq_degree]; omega
  have hN'mem : ∀ a, G.Adj v a → a ≠ u1 → a ∈ N' := fun a ha h1 => by
    rw [hN']; exact Finset.mem_erase.2 ⟨h1, (G.mem_neighborFinset v a).2 ha⟩
  have hN'adj : ∀ a ∈ N', G.Adj v a := fun a ha => by
    rw [hN'] at ha; exact (G.mem_neighborFinset v a).1 (Finset.mem_of_mem_erase ha)
  obtain ⟨x1, hx1⟩ := exists_avoid (A u1) (by have := hA_card u1 hvu1; omega)
  obtain ⟨x2, hx2⟩ := exists_avoid (insert x1 (N'.biUnion A)) (by
    have hb : (N'.biUnion A).card ≤ D := by
      calc (N'.biUnion A).card ≤ ∑ u ∈ N', (A u).card := Finset.card_biUnion_le
        _ ≤ ∑ _u ∈ N', D := Finset.sum_le_sum fun u hu => hA_card u (hN'adj u hu)
        _ = N'.card * D := by rw [Finset.sum_const, smul_eq_mul]
        _ ≤ 1 * D := Nat.mul_le_mul_right _ hN'card
        _ = D := one_mul D
    have := Finset.card_insert_le x1 (N'.biUnion A)
    omega)
  have hx2x1 : x2 ≠ x1 := fun h => hx2 (h ▸ Finset.mem_insert_self _ _)
  have hx2A : ∀ u ∈ N', x2 ∉ A u := fun u hu h =>
    hx2 (Finset.mem_insert_of_mem (Finset.mem_biUnion.2 ⟨u, hu, h⟩))
  obtain ⟨y, hy⟩ := exists_avoid
    ({x1, x2} ∪ (G.neighborFinset v).image (fun u => c' (Sum.inl u))) (by
    have h1 := Finset.card_union_le ({x1, x2} : Finset (Fin (D + 2)))
      ((G.neighborFinset v).image (fun u => c' (Sum.inl u)))
    have h2 : ({x1, x2} : Finset (Fin (D + 2))).card ≤ 2 := Finset.card_le_two
    have h3 := Finset.card_image_le (s := G.neighborFinset v) (f := fun u => c' (Sum.inl u))
    rw [card_neighborFinset_eq_degree] at h3
    omega)
  have hyx1 : y ≠ x1 := fun h => hy (Finset.mem_union_left _ (by rw [h]; simp))
  have hyx2 : y ≠ x2 := fun h => hy (Finset.mem_union_left _ (by rw [h]; simp))
  have hyN : ∀ u, G.Adj v u → y ≠ c' (Sum.inl u) := fun u hu h =>
    hy (Finset.mem_union_right _
      (Finset.mem_image.2 ⟨u, (G.mem_neighborFinset v u).2 hu, h.symm⟩))
  obtain ⟨ec, hec_def⟩ : ∃ ec : Sym2 V → Fin (D + 2), ec = fun e => if u1 ∈ e then x1 else x2 :=
    ⟨_, rfl⟩
  have hec1 : ec s(v, u1) = x1 := by rw [hec_def]; exact if_pos (Sym2.mem_mk_right v u1)
  have hec2 : ∀ a, a ≠ u1 → ec s(v, a) = x2 := by
    intro a ha
    rw [hec_def]
    apply if_neg
    rw [Sym2.mem_iff]; rintro (h' | h')
    · exact hu1v h'
    · exact ha h'.symm
  have hec : ∀ a, G.Adj v a → ec s(v, a) ∉ A a := by
    intro a ha
    by_cases h : a = u1
    · rw [h, hec1]; exact hx1
    · rw [hec2 a h]; exact hx2A a (hN'mem a ha h)
  have hec_ne_y : ∀ e, ec e ≠ y := by
    intro e
    rw [hec_def]
    dsimp only
    split_ifs
    · exact hyx1.symm
    · exact hyx2.symm
  let c : V ⊕ G.edgeSet → Fin (D + 2) :=
    Sum.elim (fun w => if w = v then y else c' (Sum.inl w))
      (fun e => if v ∈ (e : Sym2 V) then ec e else c'' e)
  have hcl : ∀ w, c (Sum.inl w) = if w = v then y else c' (Sum.inl w) := fun _ => rfl
  have hcr : ∀ (e : Sym2 V) (he : e ∈ G.edgeSet),
      c (Sum.inr ⟨e, he⟩) = if v ∈ e then ec e else c'' e := fun _ _ => rfl
  refine Nat.sInf_le (show G.TotalColorable (D + 2) from ⟨c, ?_, ?_, ?_⟩)
  · intro x w hxw
    rw [hcl, hcl]
    by_cases hx : x = v
    · have hw : w ≠ v := fun h => G.ne_of_adj hxw (hx.trans h.symm)
      rw [if_pos hx, if_neg hw]
      rw [hx] at hxw
      exact hyN w hxw
    · by_cases hw : w = v
      · rw [if_neg hx, if_pos hw]
        rw [hw] at hxw
        exact (hyN x hxw.symm).symm
      · rw [if_neg hx, if_neg hw]
        exact hc1 x w (deleteIncidenceSet_adj.2 ⟨hxw, hx, hw⟩)
  · rintro ⟨e, he⟩ ⟨f, hf⟩ hef ⟨w, hwe, hwf⟩
    simp only at hwe hwf
    have hef' : e ≠ f := fun h => hef (Subtype.ext h)
    rw [hcr e he, hcr f hf]
    by_cases hve : v ∈ e <;> by_cases hvf : v ∈ f
    · rw [if_pos hve, if_pos hvf]
      obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hve
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hvf
      have ha : G.Adj v a := he
      have hb : G.Adj v b := hf
      have hab : a ≠ b := fun h => hef' (by rw [h])
      by_cases h1 : a = u1 <;> by_cases h2 : b = u1
      · exact absurd (h1.trans h2.symm) hab
      · rw [h1, hec1, hec2 b h2]; exact hx2x1.symm
      · rw [h2, hec1, hec2 a h1]; exact hx2x1
      · exact absurd (Finset.card_le_one.1 hN'card a (hN'mem a ha h1) b (hN'mem b hb h2)) hab
    · rw [if_pos hve, if_neg hvf]
      obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hve
      have ha : G.Adj v a := he
      have hwv : w ≠ v := fun h => hvf (h ▸ hwf)
      have hwa : w = a := by
        rcases Sym2.mem_iff.1 hwe with h | h
        · exact absurd h hwv
        · exact h
      rw [hwa] at hwf
      intro heq
      exact hec a ha (by rw [heq]; exact hA_edge a f (G.ne_of_adj ha).symm hf hvf hwf)
    · rw [if_neg hve, if_pos hvf]
      obtain ⟨b, rfl⟩ := Sym2.mem_iff_exists.1 hvf
      have hb : G.Adj v b := hf
      have hwv : w ≠ v := fun h => hve (h ▸ hwe)
      have hwb : w = b := by
        rcases Sym2.mem_iff.1 hwf with h | h
        · exact absurd h hwv
        · exact h
      rw [hwb] at hwe
      intro heq
      exact hec b hb (by rw [← heq]; exact hA_edge b e (G.ne_of_adj hb).symm he hve hwe)
    · rw [if_neg hve, if_neg hvf, hc''_def e (hG'edge e he hve), hc''_def f (hG'edge f hf hvf)]
      exact hc2 ⟨e, _⟩ ⟨f, _⟩ (fun h => hef' (congrArg Subtype.val h)) ⟨w, hwe, hwf⟩
  · rintro w ⟨e, he⟩ hwe
    simp only at hwe
    rw [hcl, hcr e he]
    by_cases hve : v ∈ e
    · rw [if_pos hve]
      obtain ⟨a, rfl⟩ := Sym2.mem_iff_exists.1 hve
      have ha : G.Adj v a := he
      by_cases hwv : w = v
      · rw [if_pos hwv]; exact (hec_ne_y _).symm
      · rw [if_neg hwv]
        have hwa : w = a := by
          rcases Sym2.mem_iff.1 hwe with h | h
          · exact absurd h hwv
          · exact h
        rw [hwa]
        intro heq
        exact hec a ha (by rw [← heq]; exact hA_self a)
    · have hwv : w ≠ v := fun h => hve (h ▸ hwe)
      rw [if_neg hve, if_neg hwv, hc''_def e (hG'edge e he hve)]
      exact hc3 w ⟨e, _⟩ hwe

end OMA.P_TotalColoringR1H3R2H1

theorem OMA.solution : OMA.R_TotalColoringConjecture_total_coloring_conjecture_R1_H3_R2.H1 :=
  OMA.P_TotalColoringR1H3R2H1.h1
