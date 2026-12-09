import OMAStatements.S_mo_186126

/-!
# Proof of OMA.S_mo_186126.main

Proves both parts of `OMA.S_mo_186126.main`:
1. `corridorCount r c required deleted` equals the number of corridor-free spanning
   trees of the `r × c` grid satisfying `fits T required deleted`, proved by showing
   `force` and `avoid` implement finite-set inclusion–exclusion and matching
   `hasCorridor T` against `patterns r c` on `T ∈ trees r c`.
2. `decode` maps `Fin (corridorFreeTrees r c).card` injectively into
   `corridorFreeTrees r c` (preserving the partition invariant on remaining edges),
   hence induces the desired bijection by `Equiv.ofBijective`.
-/

namespace OMA.P_mo_186126

open OMA.S_mo_186126
open OMA.S_mo_186126.CorridorCount
open OMA.S_mo_186126.CorridorGrid
open OMA.S_mo_186126.CorridorSampling

open Classical in
private lemma card_filter_fits_split {E : Type*} [DecidableEq E]
    (F : Finset (Finset E)) (e : E) (req del : List E) :
    (F.filter (fun T => fits T req del)).card =
      (F.filter (fun T => fits T req (e :: del))).card +
        (F.filter (fun T => fits T (e :: req) del)).card := by
  have h1 : F.filter (fun T => fits T req (e :: del)) =
      (F.filter (fun T => fits T req del)).filter (fun T => e ∉ T) := by
    ext T
    simp only [Finset.mem_filter]
    simp only [fits, List.mem_cons]
    constructor
    · rintro ⟨hF, hr, hd⟩
      exact ⟨⟨hF, hr, fun x hx => hd x (Or.inr hx)⟩, hd e (Or.inl rfl)⟩
    · rintro ⟨⟨hF, hr, hd⟩, hne⟩
      exact ⟨hF, hr, fun x hx => hx.elim (fun h => h ▸ hne) (hd x)⟩
  have h2 : F.filter (fun T => fits T (e :: req) del) =
      (F.filter (fun T => fits T req del)).filter (fun T => e ∈ T) := by
    ext T
    simp only [Finset.mem_filter]
    simp only [fits, List.mem_cons]
    constructor
    · rintro ⟨hF, hr, hd⟩
      exact ⟨⟨hF, fun x hx => hr x (Or.inr hx), hd⟩, hr e (Or.inl rfl)⟩
    · rintro ⟨⟨hF, hr, hd⟩, he⟩
      exact ⟨hF, fun x hx => hx.elim (fun h => h ▸ he) (hr x), hd⟩
  have hdisj : Disjoint ((F.filter (fun T => fits T req del)).filter (fun T => e ∈ T))
      ((F.filter (fun T => fits T req del)).filter (fun T => e ∉ T)) :=
    Finset.disjoint_filter.mpr (fun _ _ he hne => hne he)
  have hunion : (F.filter (fun T => fits T req del)).filter (fun T => e ∈ T) ∪
      (F.filter (fun T => fits T req del)).filter (fun T => e ∉ T) =
      F.filter (fun T => fits T req del) := by
    ext T
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [h1, h2, Nat.add_comm, ← Finset.card_union_of_disjoint hdisj, hunion]

private lemma fits_append {E : Type*} (T : Finset E) (r₁ r₂ d₁ d₂ : List E) :
    fits T (r₁ ++ r₂) (d₁ ++ d₂) ↔ fits T r₁ d₁ ∧ fits T r₂ d₂ := by
  simp only [fits, List.mem_append]
  constructor
  · rintro ⟨hr, hd⟩
    exact ⟨⟨fun e he => hr e (Or.inl he), fun e he => hd e (Or.inl he)⟩,
      ⟨fun e he => hr e (Or.inr he), fun e he => hd e (Or.inr he)⟩⟩
  · rintro ⟨⟨hr₁, hd₁⟩, ⟨hr₂, hd₂⟩⟩
    exact ⟨fun e he => he.elim (hr₁ e) (hr₂ e), fun e he => he.elim (hd₁ e) (hd₂ e)⟩

open Classical in
private lemma force_eq {E : Type*} [DecidableEq E] (U : Finset (Finset E)) (oracle : List E → ℤ)
    (horacle : ∀ d, oracle d = ((U.filter (fun T => ∀ e ∈ d, e ∉ T)).card : ℤ))
    (required deleted : List E) :
    force oracle required deleted = ((U.filter (fun T => fits T required deleted)).card : ℤ) := by
  induction required generalizing deleted with
  | nil =>
    rw [force, horacle deleted]
    congr 2
    ext T
    simp only [Finset.mem_filter, fits, List.not_mem_nil, false_implies, implies_true, true_and]
  | cons e req ih =>
    rw [force, ih deleted, ih (e :: deleted)]
    have hcard := card_filter_fits_split U e req deleted
    omega

open Classical in
private lemma card_filter_avoid_split {E : Type*}
    (U : Finset (Finset E)) (b : List E × List E) (rest : List (List E × List E))
    (required deleted : List E) :
    (U.filter (fun T => fits T required deleted ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2)).card =
      (U.filter (fun T => fits T required deleted ∧ ∀ p ∈ b :: rest, ¬ fits T p.1 p.2)).card +
        (U.filter (fun T => fits T (b.1 ++ required) (b.2 ++ deleted) ∧
          ∀ p ∈ rest, ¬ fits T p.1 p.2)).card := by
  have h1 : U.filter (fun T => fits T required deleted ∧ ∀ p ∈ b :: rest, ¬ fits T p.1 p.2) =
      (U.filter (fun T => fits T required deleted ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2)).filter
        (fun T => ¬ fits T b.1 b.2) := by
    ext T
    simp only [Finset.mem_filter, List.mem_cons, forall_eq_or_imp]
    tauto
  have h2 : U.filter (fun T => fits T (b.1 ++ required) (b.2 ++ deleted) ∧
        ∀ p ∈ rest, ¬ fits T p.1 p.2) =
      (U.filter (fun T => fits T required deleted ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2)).filter
        (fun T => fits T b.1 b.2) := by
    ext T
    simp only [Finset.mem_filter, fits_append]
    tauto
  have hdisj : Disjoint
      ((U.filter (fun T => fits T required deleted ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2)).filter
        (fun T => fits T b.1 b.2))
      ((U.filter (fun T => fits T required deleted ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2)).filter
        (fun T => ¬ fits T b.1 b.2)) :=
    Finset.disjoint_filter.mpr (fun _ _ hb hnb => hnb hb)
  have hunion :
      (U.filter (fun T => fits T required deleted ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2)).filter
        (fun T => fits T b.1 b.2) ∪
      (U.filter (fun T => fits T required deleted ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2)).filter
        (fun T => ¬ fits T b.1 b.2) =
      U.filter (fun T => fits T required deleted ∧ ∀ p ∈ rest, ¬ fits T p.1 p.2) := by
    ext T
    simp only [Finset.mem_union, Finset.mem_filter]
    tauto
  rw [h1, h2, Nat.add_comm, ← Finset.card_union_of_disjoint hdisj, hunion]

open Classical in
private lemma avoid_eq {E : Type*} [DecidableEq E] (U : Finset (Finset E)) (oracle : List E → ℤ)
    (horacle : ∀ d, oracle d = ((U.filter (fun T => ∀ e ∈ d, e ∉ T)).card : ℤ))
    (ps : List (List E × List E)) (required deleted : List E) :
    avoid oracle ps required deleted =
      ((U.filter (fun T => fits T required deleted ∧ ∀ b ∈ ps, ¬ fits T b.1 b.2)).card : ℤ) := by
  induction ps generalizing required deleted with
  | nil =>
    simp only [avoid, List.not_mem_nil, false_implies, forall_const, and_true]
    exact force_eq U oracle horacle required deleted
  | cons b rest ih =>
    rw [avoid, ih required deleted, ih (b.1 ++ required) (b.2 ++ deleted)]
    have hcard := card_filter_avoid_split U b rest required deleted
    omega

open Classical in
private lemma ordinaryTreeCount_eq (r c : ℕ) (deleted : List (Edge r c)) :
    ordinaryTreeCount r c deleted =
      (((trees r c).filter (fun T => ∀ e ∈ deleted, e ∉ T)).card : ℤ) := by
  unfold ordinaryTreeCount trees
  congr 2
  ext T
  simp only [Finset.mem_filter, Finset.mem_powerset, Finset.subset_sdiff,
    Finset.disjoint_right, List.mem_toFinset]
  tauto

open Classical in
private lemma edgeGraph_adj_iff {r c : ℕ} {T : Finset (Edge r c)}
    (hT : T ⊆ gridEdges r c) (v w : Cell r c) :
    (edgeGraph T).Adj v w ↔ s(v, w) ∈ T := by
  rw [edgeGraph, SimpleGraph.fromEdgeSet_adj]
  refine ⟨fun h => h.1, fun hmem => ⟨hmem, ?_⟩⟩
  have hedge : s(v, w) ∈ (grid r c).edgeFinset := hT hmem
  rw [SimpleGraph.mem_edgeFinset] at hedge
  exact (grid r c).ne_of_adj hedge

open Classical in
private lemma hasCorridor_iff {r c : ℕ} {T : Finset (Edge r c)} (hT : T ⊆ gridEdges r c) :
    hasCorridor T ↔ ∃ b ∈ patterns r c, fits T b.1 b.2 := by
  have hpat : ∀ v a b : Cell r c, opposite v a b →
      (fits T (pattern v a b).1 (pattern v a b).2 ↔
        ∀ w, (edgeGraph T).Adj v w ↔ w = a ∨ w = b) := by
    intro v a b hopp
    simp only [fits, pattern, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq, List.mem_map, Finset.mem_toList, Finset.mem_filter,
      Finset.mem_univ, true_and, forall_exists_index, and_imp]
    constructor
    · rintro ⟨⟨ha, hb⟩, hforb⟩ w
      constructor
      · intro hvw
        have hmem : s(v, w) ∈ T := (edgeGraph_adj_iff hT v w).mp hvw
        have hadj : (grid r c).Adj v w := by
          have := hT hmem
          rwa [gridEdges, SimpleGraph.mem_edgeFinset] at this
        by_contra hwa
        push Not at hwa
        exact hforb (s(v, w)) w hadj hwa.1 hwa.2 rfl hmem
      · rintro (hwa | hwb)
        · rw [hwa]; exact (edgeGraph_adj_iff hT v a).mpr ha
        · rw [hwb]; exact (edgeGraph_adj_iff hT v b).mpr hb
    · intro hadj
      refine ⟨⟨(edgeGraph_adj_iff hT v a).mp ((hadj a).mpr (Or.inl rfl)),
        (edgeGraph_adj_iff hT v b).mp ((hadj b).mpr (Or.inr rfl))⟩, ?_⟩
      rintro _ w _ hwa hwb rfl hmem
      rcases (hadj w).mp ((edgeGraph_adj_iff hT v w).mpr hmem) with rfl | rfl
      · exact hwa rfl
      · exact hwb rfl
  constructor
  · rintro ⟨v, a, b, hopp, hadj⟩
    refine ⟨pattern v a b, ?_, (hpat v a b hopp).mpr hadj⟩
    simp only [patterns, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨(v, a, b), hopp, rfl⟩
  · rintro ⟨_, hmem, hfits⟩
    simp only [patterns, List.mem_map, Finset.mem_toList, Finset.mem_filter, Finset.mem_univ,
      true_and] at hmem
    rcases hmem with ⟨⟨v, a, b⟩, hopp, rfl⟩
    exact ⟨v, a, b, hopp, (hpat v a b hopp).mp hfits⟩

open Classical in
private lemma corridorCount_eq (r c : ℕ) (required deleted : List (Edge r c)) :
    corridorCount r c required deleted =
      (((corridorFreeTrees r c).filter (fun T => fits T required deleted)).card : ℤ) := by
  unfold corridorCount
  rw [avoid_eq (trees r c) (ordinaryTreeCount r c) (fun d => by rw [ordinaryTreeCount_eq]; convert rfl)]
  congr 2
  ext T
  simp only [corridorFreeTrees, Finset.mem_filter]
  constructor
  · rintro ⟨hT, hf, hn⟩
    have hsub : T ⊆ gridEdges r c := by
      simp only [trees, Finset.mem_filter, Finset.mem_powerset] at hT
      exact hT.1
    exact ⟨⟨hT, fun hc => by
      obtain ⟨b, hb, hfb⟩ := (hasCorridor_iff hsub).mp hc
      exact hn b hb hfb⟩, hf⟩
  · rintro ⟨⟨hT, hnc⟩, hf⟩
    have hsub : T ⊆ gridEdges r c := by
      simp only [trees, Finset.mem_filter, Finset.mem_powerset] at hT
      exact hT.1
    refine ⟨hT, hf, fun b hb hfb => hnc ?_⟩
    exact (hasCorridor_iff hsub).mpr ⟨b, hb, hfb⟩

open Classical in
private lemma decode_mem_and_inj {E : Type*} [DecidableEq E]
    (F : Finset (Finset E)) (ways : List E → List E → ℕ)
    (hways : ∀ req del, ways req del = (F.filter (fun T => fits T req del)).card)
    (es req del : List E)
    (hcov : ∀ T ∈ F.filter (fun T => fits T req del), ∀ e ∈ T, e ∈ es ∨ e ∈ req) :
    (∀ i, i < (F.filter (fun T => fits T req del)).card →
      decode ways es req del i ∈ F.filter (fun T => fits T req del)) ∧
    (∀ i j, i < (F.filter (fun T => fits T req del)).card →
      j < (F.filter (fun T => fits T req del)).card →
      decode ways es req del i = decode ways es req del j → i = j) := by
  induction es generalizing req del with
  | nil =>
    have huniq : ∀ T ∈ F.filter (fun T => fits T req del), T = req.toFinset := by
      intro T hT
      ext x
      have hx := hcov T hT x
      simp only [List.not_mem_nil, false_or, List.mem_toFinset] at hx ⊢
      have hfit : fits T req del := (Finset.mem_filter.mp hT).2
      exact ⟨hx, fun hxr => hfit.1 x hxr⟩
    have hcard : (F.filter (fun T => fits T req del)).card ≤ 1 := by
      rw [Finset.card_le_one]
      intro T₁ hT₁ T₂ hT₂
      rw [huniq T₁ hT₁, huniq T₂ hT₂]
    constructor
    · intro i hi
      have hne : (F.filter (fun T => fits T req del)).Nonempty :=
        Finset.card_pos.mp (lt_of_le_of_lt (Nat.zero_le i) hi)
      rcases hne with ⟨T, hT⟩
      rw [decode, ← huniq T hT]
      exact hT
    · intro i j hi hj _
      omega
  | cons e es ih =>
    have hcard := card_filter_fits_split F e req del
    have hsubB : F.filter (fun T => fits T req (e :: del)) ⊆
        F.filter (fun T => fits T req del) := by
      intro T hT
      simp only [Finset.mem_filter] at hT ⊢
      simp only [fits, List.mem_cons] at hT ⊢
      exact ⟨hT.1, hT.2.1, fun x hx => hT.2.2 x (Or.inr hx)⟩
    have hsubC : F.filter (fun T => fits T (e :: req) del) ⊆
        F.filter (fun T => fits T req del) := by
      intro T hT
      simp only [Finset.mem_filter] at hT ⊢
      simp only [fits, List.mem_cons] at hT ⊢
      exact ⟨hT.1, fun x hx => hT.2.1 x (Or.inr hx), hT.2.2⟩
    have hcovB : ∀ T ∈ F.filter (fun T => fits T req (e :: del)), ∀ x ∈ T, x ∈ es ∨ x ∈ req := by
      intro T hT x hx
      have hTA : T ∈ F.filter (fun T => fits T req del) := hsubB hT
      have hne : x ≠ e := by
        intro hxe
        subst hxe
        exact (Finset.mem_filter.mp hT).2.2 x List.mem_cons_self hx
      rcases hcov T hTA x hx with hmem | hr
      · rcases List.mem_cons.mp hmem with rfl | hes
        · exact False.elim (hne rfl)
        · exact Or.inl hes
      · exact Or.inr hr
    have hcovC : ∀ T ∈ F.filter (fun T => fits T (e :: req) del),
        ∀ x ∈ T, x ∈ es ∨ x ∈ e :: req := by
      intro T hT x hx
      have hTA : T ∈ F.filter (fun T => fits T req del) := hsubC hT
      rcases hcov T hTA x hx with hmem | hr
      · rcases List.mem_cons.mp hmem with rfl | hes
        · exact Or.inr List.mem_cons_self
        · exact Or.inl hes
      · exact Or.inr (List.mem_cons_of_mem e hr)
    obtain ⟨hmemB, hinjB⟩ := ih req (e :: del) hcovB
    obtain ⟨hmemC, hinjC⟩ := ih (e :: req) del hcovC
    have hsplit : ∀ T ∈ F.filter (fun T => fits T req (e :: del)), e ∉ T :=
      fun T hT => (Finset.mem_filter.mp hT).2.2 e List.mem_cons_self
    have hsplitC : ∀ T ∈ F.filter (fun T => fits T (e :: req) del), e ∈ T :=
      fun T hT => (Finset.mem_filter.mp hT).2.1 e List.mem_cons_self
    constructor
    · intro i hi
      dsimp only [decode]
      rw [hways req (e :: del)]
      split_ifs with hilt
      · exact hsubB (hmemB i hilt)
      · exact hsubC (hmemC (i - (F.filter (fun T => fits T req (e :: del))).card) (by omega))
    · intro i j hi hj heq
      dsimp only [decode] at heq
      rw [hways req (e :: del)] at heq
      by_cases hiB : i < (F.filter (fun T => fits T req (e :: del))).card <;>
        by_cases hjB : j < (F.filter (fun T => fits T req (e :: del))).card <;>
        simp only [hiB, hjB, ↓reduceIte] at heq
      · exact hinjB i j hiB hjB heq
      · have hmB := hmemB i hiB
        have hmC := hmemC (j - (F.filter (fun T => fits T req (e :: del))).card) (by omega)
        rw [heq] at hmB
        exact False.elim (hsplit _ hmB (hsplitC _ hmC))
      · have hmC := hmemC (i - (F.filter (fun T => fits T req (e :: del))).card) (by omega)
        have hmB := hmemB j hjB
        rw [← heq] at hmB
        exact False.elim (hsplit _ hmB (hsplitC _ hmC))
      · have hsub := hinjC (i - (F.filter (fun T => fits T req (e :: del))).card)
          (j - (F.filter (fun T => fits T req (e :: del))).card) (by omega) (by omega) heq
        omega

open Classical in
theorem main : ∀ r c : ℕ,
    (∀ required deleted : List (Edge r c),
      corridorCount r c required deleted =
        (((corridorFreeTrees r c).filter (fun T => fits T required deleted)).card : ℤ)) ∧
    (∃ b : Fin (corridorFreeTrees r c).card ≃ ↥(corridorFreeTrees r c),
      ∀ i, (b i).val =
        decode (fun required deleted => (corridorCount r c required deleted).toNat)
          (gridEdges r c).toList [] [] i.val) := by
  intro r c
  refine ⟨corridorCount_eq r c, ?_⟩
  let ways : List (Edge r c) → List (Edge r c) → ℕ :=
    fun required deleted => (corridorCount r c required deleted).toNat
  have hways : ∀ req del,
      ways req del = ((corridorFreeTrees r c).filter (fun T => fits T req del)).card := by
    intro req del
    simp only [ways, corridorCount_eq, Int.toNat_natCast]
  have hcov : ∀ T ∈ (corridorFreeTrees r c).filter (fun T => fits T [] []),
      ∀ e ∈ T, e ∈ (gridEdges r c).toList ∨ e ∈ ([] : List (Edge r c)) := by
    intro T hT e he
    left
    rw [Finset.mem_toList]
    have hfree : T ∈ corridorFreeTrees r c := (Finset.mem_filter.mp hT).1
    have htree : T ∈ trees r c := (Finset.mem_filter.mp hfree).1
    have hsub : T ⊆ gridEdges r c := (Finset.mem_powerset.mp (Finset.mem_filter.mp htree).1)
    exact hsub he
  have hfilt : (corridorFreeTrees r c).filter (fun T => fits T [] []) = corridorFreeTrees r c := by
    ext T
    simp [fits]
  obtain ⟨hmem, hinj⟩ :=
    decode_mem_and_inj (corridorFreeTrees r c) ways hways (gridEdges r c).toList [] [] hcov
  let f : Fin (corridorFreeTrees r c).card → ↥(corridorFreeTrees r c) := fun i =>
    ⟨decode ways (gridEdges r c).toList [] [] i.val, by
      have hi : i.val < ((corridorFreeTrees r c).filter (fun T => fits T [] [])).card := by
        rw [hfilt]
        exact i.isLt
      have hres := hmem i.val hi
      rw [hfilt] at hres
      exact hres⟩
  have hf_inj : Function.Injective f := by
    intro i j hij
    apply Fin.ext
    apply hinj i.val j.val
    · rw [hfilt]; exact i.isLt
    · rw [hfilt]; exact j.isLt
    · exact congrArg Subtype.val hij
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hf_inj, by simp only [Fintype.card_fin, Fintype.card_coe]⟩
  exact ⟨Equiv.ofBijective f hf_bij, fun _ => rfl⟩

end OMA.P_mo_186126

theorem OMA.solution : type_of% @OMA.S_mo_186126.main :=
  OMA.P_mo_186126.main
