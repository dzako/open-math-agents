import OMAStatements.S_mo_199123
import Mathlib

namespace OMA.Aux199123

open Finset OMA.S_mo_199123 Classical

theorem colourGraph_adj {N k : ℕ} (c : Sym2 (Fin N) → Fin k) (I : Finset (Fin k)) {p q : Fin N}
    (hpq : p ≠ q) (h : c s(p, q) ∈ I) : (colourGraph c I).Adj p q := by
  simp only [colourGraph, SimpleGraph.fromRel_adj]
  exact ⟨hpq, Or.inl h⟩

/-- P1: if every `m`-set of colours gives a disconnected graph, every cut uses at least `m + 1`
colours. -/
theorem cut_colours_ge {m N : ℕ} (c : Sym2 (Fin N) → Fin (2 * m + 1))
    (hfail : ∀ I : Finset (Fin (2 * m + 1)), I.card = m → ¬ (colourGraph c I).Connected)
    (S : Finset (Fin N)) {x y : Fin N} (hx : x ∈ S) (hy : y ∉ S) :
    m + 1 ≤ ((S ×ˢ Sᶜ).image (fun p : Fin N × Fin N => c s(p.1, p.2))).card := by
  set K := (S ×ˢ Sᶜ).image (fun p : Fin N × Fin N => c s(p.1, p.2)) with hK
  by_contra hlt
  push Not at hlt
  have hKm : K.card ≤ m := by omega
  obtain ⟨I, hKI, hIcard⟩ : ∃ I, K ⊆ I ∧ I.card = m :=
    Finset.exists_superset_card_eq hKm (by simp; omega)
  apply hfail I hIcard
  have hcross : ∀ p q : Fin N, p ∈ S → q ∉ S → (colourGraph c I).Adj p q := by
    intro p q hp hq
    apply colourGraph_adj c I (fun h => hq (by rw [← h]; exact hp))
    apply hKI
    rw [hK]
    exact mem_image.2 ⟨(p, q), by simp [hp, hq], rfl⟩
  have hreach : ∀ v, (colourGraph c I).Reachable x v := by
    intro v
    by_contra hv
    by_cases hvS : v ∈ S
    · -- y is reachable from x (else use y), and v is adjacent to y
      have hy' : (colourGraph c I).Reachable x y := by
        by_contra hy''
        exact hy'' (hcross x y hx hy).reachable
      exact hv (hy'.trans (hcross v y hvS hy).symm.reachable)
    · exact hv (hcross x v hx hvS).reachable
  refine (SimpleGraph.connected_iff _).2 ⟨fun a b => (hreach a).symm.trans (hreach b), ⟨x⟩⟩

/-- Exactness: the cut around a component of the graph of an `m`-set `I` uses exactly the
colours outside `I`. -/
theorem component_cut_colours {m N : ℕ} (c : Sym2 (Fin N) → Fin (2 * m + 1))
    (hfail : ∀ I : Finset (Fin (2 * m + 1)), I.card = m → ¬ (colourGraph c I).Connected)
    (I : Finset (Fin (2 * m + 1))) (hI : I.card = m) (x y : Fin N)
    (hxy : ¬ (colourGraph c I).Reachable x y) :
    let X := univ.filter (fun v => (colourGraph c I).Reachable x v)
    (X ×ˢ Xᶜ).image (fun p : Fin N × Fin N => c s(p.1, p.2)) = Iᶜ := by
  intro X
  have hsub : (X ×ˢ Xᶜ).image (fun p : Fin N × Fin N => c s(p.1, p.2)) ⊆ Iᶜ := by
    intro k hk
    obtain ⟨⟨p, q⟩, hpq, rfl⟩ := mem_image.1 hk
    simp only [mem_product, mem_compl, X, mem_filter, mem_univ, true_and] at hpq
    rw [mem_compl]
    intro hcI
    have hne : p ≠ q := fun h => hpq.2 (h ▸ hpq.1)
    exact hpq.2 (hpq.1.trans (colourGraph_adj c I hne hcI).reachable)
  have hge := cut_colours_ge c hfail X (x := x) (y := y)
    (by simp [X]) (by simp [X, hxy])
  have hcI : Iᶜ.card = m + 1 := by
    rw [card_compl, Fintype.card_fin, hI]; omega
  exact eq_of_subset_of_card_le hsub (by omega)


/-- The vertices reachable from `r` using colours in `I`. -/
noncomputable def rootComp {N k : ℕ} (c : Sym2 (Fin N) → Fin k) (I : Finset (Fin k)) (r : Fin N) :
    Finset (Fin N) :=
  univ.filter (fun v => (colourGraph c I).Reachable r v)

theorem rootComp_cut {m N : ℕ} (c : Sym2 (Fin N) → Fin (2 * m + 1))
    (hfail : ∀ I : Finset (Fin (2 * m + 1)), I.card = m → ¬ (colourGraph c I).Connected)
    (I : Finset (Fin (2 * m + 1))) (hI : I.card = m) (x y : Fin N)
    (hxy : ¬ (colourGraph c I).Reachable x y) :
    ((rootComp c I x) ×ˢ (rootComp c I x)ᶜ).image (fun p : Fin N × Fin N => c s(p.1, p.2)) = Iᶜ :=
  component_cut_colours c hfail I hI x y hxy

theorem conn_of_roots {N : ℕ} (G : SimpleGraph (Fin N)) (a b : Fin N) (hab : G.Reachable a b)
    (h : ∀ v, G.Reachable a v ∨ G.Reachable b v) : G.Connected := by
  have ha : ∀ v, G.Reachable a v := fun v => (h v).elim id (fun hb => hab.trans hb)
  exact (SimpleGraph.connected_iff _).2 ⟨fun x y => (ha x).symm.trans (ha y), ⟨a⟩⟩

/-- Two sets closed under the edges of two different `m`-sets of colours do not cross. -/
theorem no_cross {m N : ℕ} (hm : 2 ≤ m) (c : Sym2 (Fin N) → Fin (2 * m + 1))
    (hfail : ∀ I : Finset (Fin (2 * m + 1)), I.card = m → ¬ (colourGraph c I).Connected)
    (I I' : Finset (Fin (2 * m + 1))) (hI : I.card = m) (hI' : I'.card = m) (hne : I ≠ I')
    (X Y : Finset (Fin N))
    (hX : ∀ p q : Fin N, p ∈ X → q ∉ X → c s(p, q) ∉ I)
    (hY : ∀ p q : Fin N, p ∈ Y → q ∉ Y → c s(p, q) ∉ I')
    (a b e d : Fin N) (ha : a ∈ X ∧ a ∈ Y) (hb : b ∈ X ∧ b ∉ Y) (he : e ∉ X ∧ e ∈ Y)
    (hd : d ∉ X ∧ d ∉ Y) : False := by
  set R := (I ∪ I')ᶜ with hR
  have hX' : ∀ p q : Fin N, p ∉ X → q ∈ X → c s(p, q) ∉ I := fun p q hp hq => by
    rw [Sym2.eq_swap]; exact hX q p hq hp
  have hY' : ∀ p q : Fin N, p ∉ Y → q ∈ Y → c s(p, q) ∉ I' := fun p q hp hq => by
    rw [Sym2.eq_swap]; exact hY q p hq hp
  have memR : ∀ k, k ∉ I → k ∉ I' → k ∈ R := fun k h1 h2 => by simp [hR, h1, h2]
  have adj : ∀ (T : Finset (Fin (2 * m + 1))) (p q : Fin N), p ≠ q → c s(p, q) ∈ T →
      (colourGraph c T).Reachable p q := fun T p q hpq h => (colourGraph_adj c T hpq h).reachable
  have regions : ∀ T : Finset (Fin (2 * m + 1)), R ⊆ T → ∀ v,
      ((v ∈ X ↔ v ∈ Y) → (colourGraph c T).Reachable a v) ∧
      (¬ (v ∈ X ↔ v ∈ Y) → (colourGraph c T).Reachable b v) := by
    intro T hRT v
    have had : (colourGraph c T).Reachable a d := adj T a d (by rintro rfl; exact hd.1 ha.1)
      (hRT (memR _ (hX a d ha.1 hd.1) (hY a d ha.2 hd.2)))
    have hbe : (colourGraph c T).Reachable b e := adj T b e (by rintro rfl; exact he.1 hb.1)
      (hRT (memR _ (hX b e hb.1 he.1) (hY' b e hb.2 he.2)))
    constructor
    · intro hv
      by_cases hvX : v ∈ X
      · have hvY := hv.1 hvX
        refine had.trans (adj T d v (by rintro rfl; exact hd.1 hvX) ?_)
        rw [Sym2.eq_swap]
        exact hRT (memR _ (hX v d hvX hd.1) (hY v d hvY hd.2))
      · have hvY : v ∉ Y := fun h => hvX (hv.2 h)
        by_cases hva : a = v
        · rw [← hva]
        · exact adj T a v hva (hRT (memR _ (hX a v ha.1 hvX) (hY a v ha.2 hvY)))
    · intro hv
      by_cases hvX : v ∈ X
      · have hvY : v ∉ Y := fun h => hv ⟨fun _ => h, fun _ => hvX⟩
        refine hbe.trans (adj T e v (by rintro rfl; exact he.1 hvX) ?_)
        rw [Sym2.eq_swap]
        exact hRT (memR _ (hX v e hvX he.1) (hY' v e hvY he.2))
      · have hvY : v ∈ Y := by
          by_contra h
          exact hv ⟨fun h' => absurd h' hvX, fun h' => absurd h' h⟩
        exact adj T b v (by rintro rfl; exact hvX hb.1)
          (hRT (memR _ (hX b v hb.1 hvX) (hY' b v hb.2 hvY)))
  have connT : ∀ T : Finset (Fin (2 * m + 1)), R ⊆ T → (colourGraph c T).Reachable a b →
      (colourGraph c T).Connected := by
    intro T hRT hab
    refine conn_of_roots _ a b hab (fun v => ?_)
    by_cases hv : (v ∈ X ↔ v ∈ Y)
    · exact Or.inl ((regions T hRT v).1 hv)
    · exact Or.inr ((regions T hRT v).2 hv)
  have hUcard : m + 1 ≤ (I ∪ I').card := by
    by_contra h
    push Not at h
    have h1 : I = I ∪ I' := eq_of_subset_of_card_le subset_union_left (by omega)
    have hsub : I' ⊆ I := by rw [h1]; exact subset_union_right
    exact hne (eq_of_subset_of_card_le hsub (by omega)).symm
  have hRcard : R.card + (I ∪ I').card = 2 * m + 1 := by
    rw [hR, card_compl, Fintype.card_fin]
    have := card_le_univ (I ∪ I')
    rw [Fintype.card_fin] at this
    omega
  have ext : ∀ S : Finset (Fin (2 * m + 1)), S.card ≤ m → ∃ T, S ⊆ T ∧ T.card = m :=
    fun S hS => Finset.exists_superset_card_eq hS (by simp; omega)
  have hab_ne : a ≠ b := by rintro rfl; exact hb.2 ha.2
  by_cases hsmall : R.card + 1 ≤ m
  · -- an `m`-set containing `R` and the colour of `ab`
    obtain ⟨T, hT, hTc⟩ := ext (insert (c s(a, b)) R)
      (le_trans (card_insert_le _ _) hsmall)
    apply hfail T hTc
    exact connT T (fun x hx => hT (mem_insert_of_mem hx))
      (adj T a b hab_ne (hT (mem_insert_self _ _)))
  · have hReq : R.card = m := by omega
    by_cases hcross : ∃ z z' : Fin N, (z ∈ X ↔ z ∈ Y) ∧ ¬ (z' ∈ X ↔ z' ∈ Y) ∧ c s(z, z') ∈ R
    · obtain ⟨z, z', hz, hz', hk⟩ := hcross
      apply hfail R hReq
      refine connT R (Subset.refl _) ?_
      have hzz : z ≠ z' := by rintro rfl; exact hz' hz
      exact ((regions R (Subset.refl _) z).1 hz).trans
        ((adj R z z' hzz hk).trans ((regions R (Subset.refl _) z').2 hz').symm)
    · simp only [not_exists, not_and] at hcross
      -- every crossing edge has a colour in exactly one of `I`, `I'`
      have cross : ∀ z z' : Fin N, (z ∈ X ↔ z ∈ Y) → ¬ (z' ∈ X ↔ z' ∈ Y) →
          c s(z, z') ∉ I ∨ c s(z, z') ∉ I' := by
        intro z z' hz hz'
        by_cases h1 : z ∈ X
        · have h1' : z ∈ Y := hz.1 h1
          by_cases h2 : z' ∈ X
          · have h2' : z' ∉ Y := fun h => hz' ⟨fun _ => h, fun _ => h2⟩
            exact Or.inr (hY z z' h1' h2')
          · exact Or.inl (hX z z' h1 h2)
        · have h1' : z ∉ Y := fun h => h1 (hz.2 h)
          by_cases h2 : z' ∈ X
          · exact Or.inl (hX' z z' h1 h2)
          · have h2' : z' ∈ Y := by
              by_contra h
              exact hz' ⟨fun h' => absurd h' h2, fun h' => absurd h' h⟩
            exact Or.inr (hY' z z' h1' h2')
      have hU : (I ∪ I').card = m + 1 := by omega
      have hd1 : (I \ I').card = 1 := by
        have := card_sdiff_add_card (s := I) (t := I')
        omega
      have hd2 : (I' \ I).card = 1 := by
        have := card_sdiff_add_card (s := I') (t := I)
        rw [union_comm] at this
        omega
      obtain ⟨T, hT, hTc⟩ := ext ((I \ I') ∪ (I' \ I))
        (le_trans (card_union_le _ _) (by omega))
      have inT : ∀ z z' : Fin N, (z ∈ X ↔ z ∈ Y) → ¬ (z' ∈ X ↔ z' ∈ Y) →
          (colourGraph c T).Reachable z z' := by
        intro z z' hz hz'
        have hzz : z ≠ z' := by rintro rfl; exact hz' hz
        apply adj T z z' hzz
        apply hT
        have hnR := hcross z z' hz hz'
        have hUk : c s(z, z') ∈ I ∪ I' := by
          by_contra h
          exact hnR (by simp only [hR, mem_compl]; exact h)
        rcases mem_union.1 hUk with h | h
        · rcases cross z z' hz hz' with h' | h'
          · exact absurd h h'
          · exact mem_union_left _ (mem_sdiff.2 ⟨h, h'⟩)
        · rcases cross z z' hz hz' with h' | h'
          · exact mem_union_right _ (mem_sdiff.2 ⟨h, h'⟩)
          · exact absurd h h'
      have hza : (a ∈ X ↔ a ∈ Y) := ⟨fun _ => ha.2, fun _ => ha.1⟩
      have hzb : ¬ (b ∈ X ↔ b ∈ Y) := fun h => hb.2 (h.1 hb.1)
      apply hfail T hTc
      refine conn_of_roots _ a b (inT a b hza hzb) (fun v => ?_)
      by_cases hv : (v ∈ X ↔ v ∈ Y)
      · exact Or.inr (inT v b hv hzb).symm
      · exact Or.inl (inT a v hza hv)


theorem rootComp_closed {N k : ℕ} (c : Sym2 (Fin N) → Fin k) (I : Finset (Fin k)) (r : Fin N) :
    ∀ p q : Fin N, p ∈ rootComp c I r → q ∉ rootComp c I r → c s(p, q) ∉ I := by
  intro p q hp hq hk
  simp only [rootComp, mem_filter, mem_univ, true_and] at hp hq
  have hpq : p ≠ q := by rintro rfl; exact hq hp
  exact hq (hp.trans (colourGraph_adj c I hpq hk).reachable)

theorem mem_rootComp_self {N k : ℕ} (c : Sym2 (Fin N) → Fin k) (I : Finset (Fin k)) (r : Fin N) :
    r ∈ rootComp c I r := by
  simp [rootComp]

/-- Counting: the root components of the `m`-sets of colours form chains, so
`C(2m+1, m) ≤ N ^ 2`. -/
theorem choose_le_sq {m N : ℕ} (hm : 2 ≤ m) (c : Sym2 (Fin N) → Fin (2 * m + 1)) (hN : 0 < N)
    (hfail : ∀ I : Finset (Fin (2 * m + 1)), I.card = m → ¬ (colourGraph c I).Connected) :
    (2 * m + 1).choose m ≤ N * N := by
  set r : Fin N := ⟨0, hN⟩
  set S := (univ : Finset (Fin (2 * m + 1))).powersetCard m with hS
  have hnot : ∀ I ∈ S, ∃ y, y ∉ rootComp c I r := by
    intro I hI
    by_contra h
    push Not at h
    apply hfail I (mem_powersetCard.1 hI).2
    refine conn_of_roots _ r r (SimpleGraph.Reachable.refl r) (fun v => Or.inl ?_)
    have := h v
    simpa [rootComp] using this
  have hinj : ∀ I ∈ S, ∀ I' ∈ S, rootComp c I r = rootComp c I' r → I = I' := by
    intro I hI I' hI' h
    obtain ⟨y, hy⟩ := hnot I hI
    obtain ⟨y', hy'⟩ := hnot I' hI'
    have e1 := rootComp_cut c hfail I (mem_powersetCard.1 hI).2 r y
      (by simpa [rootComp] using hy)
    have e2 := rootComp_cut c hfail I' (mem_powersetCard.1 hI').2 r y'
      (by simpa [rootComp] using hy')
    rw [h] at e1
    have : Iᶜ = I'ᶜ := by rw [← e1, ← e2]
    exact compl_injective this
  have hnest : ∀ u, ∀ I ∈ S, ∀ I' ∈ S, u ∉ rootComp c I r → u ∉ rootComp c I' r →
      rootComp c I r ⊆ rootComp c I' r ∨ rootComp c I' r ⊆ rootComp c I r := by
    intro u I hI I' hI' hu hu'
    by_cases hII : I = I'
    · subst hII
      exact Or.inl (Subset.refl _)
    by_contra hcon
    push Not at hcon
    obtain ⟨b, hb1, hb2⟩ := not_subset.1 hcon.1
    obtain ⟨e, he1, he2⟩ := not_subset.1 hcon.2
    exact no_cross hm c hfail I I' (mem_powersetCard.1 hI).2 (mem_powersetCard.1 hI').2 hII
      (rootComp c I r) (rootComp c I' r) (rootComp_closed c I r) (rootComp_closed c I' r)
      r b e u ⟨mem_rootComp_self c I r, mem_rootComp_self c I' r⟩ ⟨hb1, hb2⟩ ⟨he2, he1⟩ ⟨hu, hu'⟩
  have hu_bound : ∀ u : Fin N, (S.filter (fun I => u ∉ rootComp c I r)).card ≤ N := by
    intro u
    calc (S.filter (fun I => u ∉ rootComp c I r)).card ≤ (range N).card := by
          apply card_le_card_of_injOn (fun I => (rootComp c I r).card)
          · intro I hI
            have hI' : I ∈ S ∧ u ∉ rootComp c I r := mem_filter.1 hI
            have hss : rootComp c I r ⊂ univ :=
              (ssubset_iff_of_subset (subset_univ _)).2 ⟨u, mem_univ _, hI'.2⟩
            have := card_lt_card hss
            rw [card_univ, Fintype.card_fin] at this
            exact mem_range.2 this
          · intro I hI I' hI' h
            have hI1 : I ∈ S ∧ u ∉ rootComp c I r := mem_filter.1 hI
            have hI2 : I' ∈ S ∧ u ∉ rootComp c I' r := mem_filter.1 hI'
            have h' : (rootComp c I r).card = (rootComp c I' r).card := h
            apply hinj I hI1.1 I' hI2.1
            rcases hnest u I hI1.1 I' hI2.1 hI1.2 hI2.2 with hs | hs
            · exact eq_of_subset_of_card_le hs (by omega)
            · exact (eq_of_subset_of_card_le hs (by omega)).symm
      _ = N := card_range N
  have hdc : ∑ u : Fin N, (S.filter (fun I => u ∉ rootComp c I r)).card =
      ∑ I ∈ S, (univ.filter (fun u => u ∉ rootComp c I r)).card := by
    simp only [card_filter]
    exact sum_comm
  have hlow : S.card ≤ ∑ I ∈ S, (univ.filter (fun u => u ∉ rootComp c I r)).card := by
    calc S.card = ∑ _I ∈ S, 1 := by simp
      _ ≤ _ := by
        apply sum_le_sum
        intro I hI
        obtain ⟨y, hy⟩ := hnot I hI
        exact card_pos.2 ⟨y, mem_filter.2 ⟨mem_univ _, hy⟩⟩
  have hup : ∑ u : Fin N, (S.filter (fun I => u ∉ rootComp c I r)).card ≤ N * N := by
    calc ∑ u : Fin N, (S.filter (fun I => u ∉ rootComp c I r)).card ≤ ∑ _u : Fin N, N :=
          sum_le_sum (fun u _ => hu_bound u)
      _ = N * N := by simp
  have hScard : S.card = (2 * m + 1).choose m := by
    rw [hS, card_powersetCard, card_univ, Fintype.card_fin]
  omega

theorem two_pow_le_choose (m : ℕ) : 2 ^ (2 * m + 1) ≤ (2 * m + 2) * (2 * m + 1).choose m := by
  rw [← Nat.sum_range_choose]
  calc ∑ i ∈ range (2 * m + 1 + 1), (2 * m + 1).choose i
      ≤ ∑ _i ∈ range (2 * m + 1 + 1), (2 * m + 1).choose ((2 * m + 1) / 2) :=
        sum_le_sum (fun i _ => Nat.choose_le_middle i (2 * m + 1))
    _ = (2 * m + 2) * (2 * m + 1).choose m := by
        rw [sum_const, card_range, smul_eq_mul]
        congr 2
        omega

theorem pow_le_sq {m N : ℕ} (hm : 2 ≤ m) (c : Sym2 (Fin N) → Fin (2 * m + 1)) (hN : 0 < N)
    (hfail : ∀ I : Finset (Fin (2 * m + 1)), I.card = m → ¬ (colourGraph c I).Connected) :
    2 ^ m ≤ N * N := by
  have h1 := choose_le_sq hm c hN hfail
  have h2 := two_pow_le_choose m
  have h3 : m + 1 ≤ 2 ^ m := Nat.lt_two_pow_self
  have h4 : 2 ^ (2 * m + 1) ≤ 2 ^ (m + 1) * (N * N) := by
    calc 2 ^ (2 * m + 1) ≤ (2 * m + 2) * (2 * m + 1).choose m := h2
      _ ≤ 2 ^ (m + 1) * (N * N) := by
        apply Nat.mul_le_mul
        · rw [pow_succ]; omega
        · exact h1
  have h5 : 2 ^ (2 * m + 1) = 2 ^ (m + 1) * 2 ^ m := by rw [← pow_add]; ring_nf
  rw [h5] at h4
  exact Nat.le_of_mul_le_mul_left h4 (by positivity)

open Asymptotics Filter in
theorem reduction2
    (H : ∀ (m N : ℕ) (c : Sym2 (Fin N) → Fin (2 * m + 1)), 2 ≤ m → 0 < N →
      (∀ I : Finset (Fin (2 * m + 1)), I.card = m → ¬ (colourGraph c I).Connected) →
        2 ^ m ≤ N * N) :
    ∀ n : ℕ → ℕ, (∀ m, 0 < n m) →
      (fun m : ℕ => Real.log (n m)) =o[atTop] (fun m : ℕ => (m : ℝ)) →
      ∀ᶠ m in atTop, ∀ c : Sym2 (Fin (n m)) → Fin (2 * m + 1),
        ∃ I : Finset (Fin (2 * m + 1)), I.card = m ∧ (colourGraph c I).Connected := by
  intro n hn ho
  have hl2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hev := ho.bound (show (0 : ℝ) < Real.log 2 / 4 by positivity)
  filter_upwards [hev, eventually_ge_atTop 2] with m hm hm2 c
  by_contra hcon
  push Not at hcon
  have hfail : ∀ I : Finset (Fin (2 * m + 1)), I.card = m → ¬ (colourGraph c I).Connected :=
    fun I hI hc => hcon I hI hc
  have h1 := H m (n m) c hm2 (hn m) hfail
  have h1r : (2 : ℝ) ^ m ≤ (n m : ℝ) * (n m : ℝ) := by exact_mod_cast h1
  have hnm : (0 : ℝ) < n m := by exact_mod_cast hn m
  have h2 : Real.log ((2 : ℝ) ^ m) ≤ Real.log ((n m : ℝ) * (n m : ℝ)) :=
    Real.log_le_log (by positivity) h1r
  rw [Real.log_pow, Real.log_mul hnm.ne' hnm.ne'] at h2
  have hlog_nn : 0 ≤ Real.log (n m) := Real.log_nonneg (by exact_mod_cast hn m)
  rw [Real.norm_of_nonneg hlog_nn, Real.norm_of_nonneg (by positivity)] at hm
  have hm2' : (2 : ℝ) ≤ m := by exact_mod_cast hm2
  nlinarith [mul_pos hl2 (by linarith : (0 : ℝ) < m)]

end OMA.Aux199123

theorem OMA.solution : type_of% @OMA.S_mo_199123.main :=
  OMA.Aux199123.reduction2 (fun _m _N c hm hN hfail => OMA.Aux199123.pow_le_sq hm c hN hfail)
