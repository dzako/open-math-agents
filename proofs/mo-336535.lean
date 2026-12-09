import OMAStatements.S_mo_336535
import Mathlib

namespace K336

theorem fib {τ V : Type} [DecidableEq V] (T : Finset τ) (f : τ → V) (e : ℕ)
    (hf : ∀ i, (T.filter (fun s => f s = i)).card = e) (I : Finset V) :
    (T.filter (fun s => f s ∈ I)).card = e * I.card := by
  rw [Finset.card_eq_sum_card_fiberwise (f := f) (s := T.filter (fun s => f s ∈ I)) (t := I)
    (by intro x hx; exact (Finset.mem_filter.1 hx).2)]
  have : ∀ i ∈ I, ((T.filter (fun s => f s ∈ I)).filter (fun s => f s = i)).card = e := by
    intro i hi
    rw [Finset.filter_filter, ← hf i]
    congr 1
    apply Finset.filter_congr
    intro x _
    constructor
    · exact fun h => h.2
    · intro h; exact ⟨h ▸ hi, h⟩
  rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_comm]

theorem rk {τ V : Type} [DecidableEq τ] [Fintype V] [DecidableEq V] (a b : τ → V) :
    ∀ (d : ℕ) (T : Finset τ), (∀ i, (T.filter (fun s => a s = i)).card = d) →
      (∀ j, (T.filter (fun s => b s = j)).card = d) →
      ∃ c : τ → ℕ, (∀ s ∈ T, c s < d) ∧
        ∀ s ∈ T, ∀ t ∈ T, s ≠ t → c s = c t → a s ≠ a t ∧ b s ≠ b t := by
  intro d
  induction d with
  | zero =>
    intro T ha _
    have hT : T = ∅ := by
      ext s
      simp only [Finset.notMem_empty, iff_false]
      intro hs
      have h1 := ha (a s)
      rw [Finset.card_eq_zero] at h1
      have : s ∈ T.filter (fun x => a x = a s) := Finset.mem_filter.2 ⟨hs, rfl⟩
      rw [h1] at this
      exact Finset.notMem_empty _ this
    subst hT
    exact ⟨fun _ => 0, by simp, by simp⟩
  | succ d ih =>
    intro T ha hb
    let t : V → Finset V := fun i => (T.filter (fun s => a s = i)).image b
    have hall : ∀ I : Finset V, I.card ≤ (I.biUnion t).card := by
      intro I
      have h1 := fib T a (d + 1) ha I
      have h2 := fib T b (d + 1) hb (I.biUnion t)
      have h3 : T.filter (fun s => a s ∈ I) ⊆ T.filter (fun s => b s ∈ I.biUnion t) := by
        intro s hs
        rw [Finset.mem_filter] at hs ⊢
        refine ⟨hs.1, ?_⟩
        rw [Finset.mem_biUnion]
        refine ⟨a s, hs.2, ?_⟩
        exact Finset.mem_image.2 ⟨s, Finset.mem_filter.2 ⟨hs.1, rfl⟩, rfl⟩
      have := Finset.card_le_card h3
      rw [h1, h2] at this
      exact Nat.le_of_mul_le_mul_left this (Nat.succ_pos d)
    obtain ⟨f, finj, fmem⟩ := (Finset.all_card_le_biUnion_card_iff_exists_injective t).1 hall
    have hex : ∀ i, ∃ s ∈ T, a s = i ∧ b s = f i := by
      intro i
      have := fmem i
      simp only [t, Finset.mem_image, Finset.mem_filter] at this
      obtain ⟨s, ⟨hs, has⟩, hbs⟩ := this
      exact ⟨s, hs, has, hbs⟩
    choose e heT hea heb using hex
    have fsurj : Function.Surjective f := Finite.injective_iff_surjective.1 finj
    let M := Finset.univ.image e
    have hmemM : ∀ s, s ∈ M ↔ ∃ i, e i = s := by
      intro s; simp [M]
    have ha' : ∀ i, ((T \ M).filter (fun s => a s = i)).card = d := by
      intro i
      have : (T \ M).filter (fun s => a s = i) = (T.filter (fun s => a s = i)).erase (e i) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, hmemM]
        constructor
        · rintro ⟨⟨hs, hM⟩, hai⟩
          exact ⟨fun h => hM ⟨i, h.symm⟩, hs, hai⟩
        · rintro ⟨hne, hs, hai⟩
          refine ⟨⟨hs, ?_⟩, hai⟩
          rintro ⟨j, rfl⟩
          rw [hea] at hai
          subst hai
          exact hne rfl
      rw [this, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨heT i, hea i⟩), ha i]
      rfl
    have hb' : ∀ j, ((T \ M).filter (fun s => b s = j)).card = d := by
      intro j
      obtain ⟨i, rfl⟩ := fsurj j
      have : (T \ M).filter (fun s => b s = f i) = (T.filter (fun s => b s = f i)).erase (e i) := by
        ext s
        simp only [Finset.mem_filter, Finset.mem_sdiff, Finset.mem_erase, hmemM]
        constructor
        · rintro ⟨⟨hs, hM⟩, hbi⟩
          exact ⟨fun h => hM ⟨i, h.symm⟩, hs, hbi⟩
        · rintro ⟨hne, hs, hbi⟩
          refine ⟨⟨hs, ?_⟩, hbi⟩
          rintro ⟨j, rfl⟩
          rw [heb] at hbi
          have := finj hbi
          subst this
          exact hne rfl
      rw [this, Finset.card_erase_of_mem (Finset.mem_filter.2 ⟨heT i, heb i⟩), hb (f i)]
      rfl
    obtain ⟨c', hlt, hprop⟩ := ih (T \ M) ha' hb'
    refine ⟨fun s => if s ∈ M then d else c' s, ?_, ?_⟩
    · intro s hs
      by_cases hM : s ∈ M
      · simp [hM]
      · simp only [hM, if_false]
        exact Nat.lt_succ_of_lt (hlt s (Finset.mem_sdiff.2 ⟨hs, hM⟩))
    · intro s hs u hu hsu hc
      by_cases hsM : s ∈ M <;> by_cases huM : u ∈ M
      · obtain ⟨i, rfl⟩ := (hmemM s).1 hsM
        obtain ⟨j, rfl⟩ := (hmemM u).1 huM
        have hij : i ≠ j := fun h => hsu (h ▸ rfl)
        rw [hea, hea, heb, heb]
        exact ⟨hij, fun h => hij (finj h)⟩
      · simp only [hsM, huM, if_true, if_false] at hc
        exact absurd hc (Nat.ne_of_gt (hlt u (Finset.mem_sdiff.2 ⟨hu, huM⟩)))
      · simp only [hsM, huM, if_true, if_false] at hc
        exact absurd hc (Nat.ne_of_lt (hlt s (Finset.mem_sdiff.2 ⟨hs, hsM⟩)))
      · simp only [hsM, huM, if_false] at hc
        exact hprop s (Finset.mem_sdiff.2 ⟨hs, hsM⟩) u (Finset.mem_sdiff.2 ⟨hu, huM⟩) hsu hc

theorem fds {X Y : Type} (s : Finset X) (t : Finset Y) (p : X ⊕ Y → Prop) [DecidablePred p] :
    ((s.disjSum t).filter p).card =
      (s.filter (fun x => p (Sum.inl x))).card + (t.filter (fun y => p (Sum.inr y))).card := by
  rw [← Finset.card_disjSum]
  congr 1
  ext x
  cases x <;> simp

theorem kb {E α β : Type} [DecidableEq E] [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (a : E → α) (b : E → β) (d : ℕ) (T : Finset E)
    (ha : ∀ i, (T.filter (fun s => a s = i)).card ≤ d)
    (hb : ∀ j, (T.filter (fun s => b s = j)).card ≤ d) :
    ∃ c : E → ℕ, (∀ s ∈ T, c s < d) ∧
      ∀ s ∈ T, ∀ t ∈ T, s ≠ t → c s = c t → a s ≠ a t ∧ b s ≠ b t := by
  classical
  let dA : α → ℕ := fun i => (T.filter (fun s => a s = i)).card
  let dB : β → ℕ := fun j => (T.filter (fun s => b s = j)).card
  let PA : Finset (α × ℕ) := Finset.univ.biUnion (fun i => {i} ×ˢ Finset.range (d - dA i))
  let PB : Finset (β × ℕ) := Finset.univ.biUnion (fun j => {j} ×ˢ Finset.range (d - dB j))
  have hPA : ∀ i, (PA.filter (fun p => p.1 = i)).card = d - dA i := by
    intro i
    have : PA.filter (fun p => p.1 = i) = {i} ×ˢ Finset.range (d - dA i) := by
      ext ⟨j, r⟩
      simp only [PA, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
      constructor
      · rintro ⟨⟨k, rfl, hr⟩, rfl⟩; exact ⟨rfl, hr⟩
      · rintro ⟨rfl, hr⟩; exact ⟨⟨j, rfl, hr⟩, rfl⟩
    rw [this, Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]
  have hPB : ∀ j, (PB.filter (fun p => p.1 = j)).card = d - dB j := by
    intro j
    have : PB.filter (fun p => p.1 = j) = {j} ×ˢ Finset.range (d - dB j) := by
      ext ⟨i, r⟩
      simp only [PB, Finset.mem_filter, Finset.mem_biUnion, Finset.mem_univ, true_and,
        Finset.mem_product, Finset.mem_singleton, Finset.mem_range]
      constructor
      · rintro ⟨⟨k, rfl, hr⟩, rfl⟩; exact ⟨rfl, hr⟩
      · rintro ⟨rfl, hr⟩; exact ⟨⟨i, rfl, hr⟩, rfl⟩
    rw [this, Finset.card_product, Finset.card_singleton, Finset.card_range, one_mul]
  let T' : Finset (E ⊕ E ⊕ (α × ℕ) ⊕ (β × ℕ)) := T.disjSum (T.disjSum (PA.disjSum PB))
  let A' : E ⊕ E ⊕ (α × ℕ) ⊕ (β × ℕ) → α ⊕ β :=
    Sum.elim (fun s => Sum.inl (a s)) (Sum.elim (fun s => Sum.inr (b s))
      (Sum.elim (fun p => Sum.inl p.1) (fun p => Sum.inr p.1)))
  let B' : E ⊕ E ⊕ (α × ℕ) ⊕ (β × ℕ) → α ⊕ β :=
    Sum.elim (fun s => Sum.inr (b s)) (Sum.elim (fun s => Sum.inl (a s))
      (Sum.elim (fun p => Sum.inl p.1) (fun p => Sum.inr p.1)))
  have hA' : ∀ v, (T'.filter (fun x => A' x = v)).card = d := by
    intro v
    simp only [T', fds]
    cases v with
    | inl i =>
      simp only [A', Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, reduceCtorEq, Finset.filter_false,
        Finset.card_empty, add_zero, zero_add]
      rw [hPA i]
      have := ha i
      simp only [dA]
      omega
    | inr j =>
      simp only [A', Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq, reduceCtorEq, Finset.filter_false,
        Finset.card_empty, add_zero, zero_add]
      rw [hPB j]
      have := hb j
      simp only [dB]
      omega
  have hB' : ∀ v, (T'.filter (fun x => B' x = v)).card = d := by
    intro v
    simp only [T', fds]
    cases v with
    | inl i =>
      simp only [B', Sum.elim_inl, Sum.elim_inr, Sum.inl.injEq, reduceCtorEq, Finset.filter_false,
        Finset.card_empty, add_zero, zero_add]
      rw [hPA i]
      have := ha i
      simp only [dA]
      omega
    | inr j =>
      simp only [B', Sum.elim_inl, Sum.elim_inr, Sum.inr.injEq, reduceCtorEq, Finset.filter_false,
        Finset.card_empty, add_zero, zero_add]
      rw [hPB j]
      have := hb j
      simp only [dB]
      omega
  obtain ⟨c, hlt, hprop⟩ := rk A' B' d T' hA' hB'
  refine ⟨fun s => c (Sum.inl s), fun s hs => hlt _ (by simp [T', hs]), ?_⟩
  intro s hs t ht hst hc
  have := hprop (Sum.inl s) (by simp [T', hs]) (Sum.inl t) (by simp [T', ht])
    (fun h => hst (Sum.inl_injective h)) hc
  simp only [A', B', Sum.elim_inl, ne_eq, Sum.inl.injEq, Sum.inr.injEq] at this
  exact this

end K336

open OMA.S_mo_336535

namespace K336

def PT' {E ι : Type} (F : ι → Finset E) (S : Finset E) : Prop :=
  ∃ g : E → Option ι, Set.InjOn g S ∧ ∀ s ∈ S, ∃ i, g s = some i ∧ s ∈ F i

theorem pt_iff {E ι : Type} [DecidableEq E] [Fintype ι] [DecidableEq ι] (F : ι → Finset E)
    (S : Finset E) : IsPartialTransversal F S ↔ PT' F S := by
  classical
  constructor
  · rintro ⟨I, f, finj, fmem, fimg⟩
    have hex : ∀ s ∈ S, ∃ i : I, f i = s := by
      intro s hs
      rw [← fimg] at hs
      obtain ⟨i, _, hi⟩ := Finset.mem_image.1 hs
      exact ⟨i, hi⟩
    refine ⟨fun s => if h : ∃ i : I, f i = s then some (Classical.choose h).1 else none, ?_, ?_⟩
    · intro s hs t ht hst
      have hs' := hex s hs
      have ht' := hex t ht
      dsimp only at hst
      rw [dif_pos hs', dif_pos ht'] at hst
      have h1 : Classical.choose hs' = Classical.choose ht' := Subtype.ext (Option.some.inj hst)
      rw [← Classical.choose_spec hs', ← Classical.choose_spec ht', h1]
    · intro s hs
      have hs' := hex s hs
      refine ⟨(Classical.choose hs').1, by dsimp only; rw [dif_pos hs'], ?_⟩
      have := fmem (Classical.choose hs')
      rwa [Classical.choose_spec hs'] at this
  · rintro ⟨g, ginj, gmem⟩
    let I : Finset ι := Finset.univ.filter (fun i => ∃ s ∈ S, g s = some i)
    have hI : ∀ i : I, ∃ s ∈ S, g s = some i.1 := fun i => (Finset.mem_filter.1 i.2).2
    let f : I → E := fun i => Classical.choose (hI i)
    have hf1 : ∀ i, f i ∈ S := fun i => (Classical.choose_spec (hI i)).1
    have hf2 : ∀ i, g (f i) = some i.1 := fun i => (Classical.choose_spec (hI i)).2
    refine ⟨I, f, ?_, ?_, ?_⟩
    · intro i j hij
      apply Subtype.ext
      have := hf2 i
      rw [hij, hf2 j] at this
      exact (Option.some.inj this).symm
    · intro i
      obtain ⟨i', hi', hmem⟩ := gmem (f i) (hf1 i)
      rw [hf2 i] at hi'
      rw [Option.some.inj hi']
      exact hmem
    · ext s
      simp only [Finset.mem_image, Finset.mem_attach, true_and]
      constructor
      · rintro ⟨i, rfl⟩
        exact hf1 i
      · intro hs
        obtain ⟨i, hi, _⟩ := gmem s hs
        have hiI : i ∈ I := Finset.mem_filter.2 ⟨Finset.mem_univ _, s, hs, hi⟩
        refine ⟨⟨i, hiI⟩, ?_⟩
        apply ginj (hf1 _) hs
        rw [hf2, hi]

theorem fwd {E ι : Type} [DecidableEq E] (d : ℕ) (F : ι → Finset E) (X : Fin d → Finset E)
    (S : Finset E) (hU : Finset.univ.biUnion X = S) (h : ∀ k, PT' F (X k)) :
    PT' (repeatFamily d F) S := by
  classical
  choose g hinj hmem using h
  have hex : ∀ s ∈ S, ∃ k, s ∈ X k := by
    intro s hs
    rw [← hU] at hs
    simpa using hs
  refine ⟨fun s => if h : ∃ k, s ∈ X k then
    (g (Classical.choose h) s).map (fun i => (i, Classical.choose h)) else none, ?_, ?_⟩
  · intro s hs t ht hst
    have hs' := hex s hs
    have ht' := hex t ht
    dsimp only at hst
    rw [dif_pos hs', dif_pos ht'] at hst
    obtain ⟨i, hi, _⟩ := hmem _ s (Classical.choose_spec hs')
    obtain ⟨j, hj, _⟩ := hmem _ t (Classical.choose_spec ht')
    rw [hi, hj] at hst
    simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hst
    obtain ⟨hij, hk⟩ := hst
    have htk : t ∈ X (Classical.choose hs') := by rw [hk]; exact Classical.choose_spec ht'
    have hj' : g (Classical.choose hs') t = some j := by rw [hk]; exact hj
    apply hinj _ (Classical.choose_spec hs') htk
    rw [hi, hj', hij]
  · intro s hs
    have hs' := hex s hs
    obtain ⟨i, hi, hm⟩ := hmem _ s (Classical.choose_spec hs')
    refine ⟨(i, Classical.choose hs'), ?_, hm⟩
    dsimp only
    rw [dif_pos hs', hi]
    rfl

theorem degbound {E ι : Type} [DecidableEq ι] [Fintype ι] (d : ℕ) (F : ι → Finset E) (S : Finset E)
    (g : E → Option (ι × Fin d)) (ginj : Set.InjOn g S)
    (gmem : ∀ s ∈ S, ∃ p, g s = some p ∧ s ∈ repeatFamily d F p) (i : Option ι) :
    (S.filter (fun s => (g s).map Prod.fst = i)).card ≤ d := by
  classical
  cases i with
  | none =>
    have : S.filter (fun s => (g s).map Prod.fst = none) = ∅ := by
      apply Finset.filter_eq_empty_iff.2
      intro s hs
      obtain ⟨p, hp, _⟩ := gmem s hs
      rw [hp]
      simp
    rw [this]
    simp
  | some j =>
    calc (S.filter (fun s => (g s).map Prod.fst = some j)).card
        ≤ ((Finset.univ : Finset (Fin d)).image (fun k => some (j, k))).card := by
          apply Finset.card_le_card_of_injOn g
          · intro s hs
            have hs' := Finset.mem_filter.1 hs
            obtain ⟨p, hp, _⟩ := gmem s hs'.1
            have h2 := hs'.2
            rw [hp] at h2 ⊢
            simp only [Option.map_some, Option.some.injEq] at h2
            simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
              Option.some.injEq]
            exact ⟨p.2, by rw [← h2]⟩
          · exact ginj.mono (fun s hs => (Finset.mem_filter.1 hs).1)
      _ ≤ (Finset.univ : Finset (Fin d)).card := Finset.card_image_le
      _ = d := by simp

theorem colclass {E ι κ : Type} [DecidableEq E] (d : ℕ) (F : ι → Finset E) (S : Finset E)
    (g : E → Option (ι × Fin d))
    (gmem : ∀ s ∈ S, ∃ p, g s = some p ∧ s ∈ repeatFamily d F p) (c : E → ℕ)
    (other : E → κ)
    (hprop : ∀ s ∈ S, ∀ t ∈ S, s ≠ t → c s = c t →
      (g s).map Prod.fst ≠ (g t).map Prod.fst ∧ other s ≠ other t) (k : ℕ) :
    PT' F (S.filter (fun s => c s = k)) := by
  refine ⟨fun s => (g s).map Prod.fst, ?_, ?_⟩
  · intro s hs t ht hst
    have hs' := Finset.mem_filter.1 hs
    have ht' := Finset.mem_filter.1 ht
    by_contra hne
    exact (hprop s hs'.1 t ht'.1 hne (by rw [hs'.2, ht'.2])).1 hst
  · intro s hs
    obtain ⟨p, hp, hm⟩ := gmem s (Finset.mem_filter.1 hs).1
    exact ⟨p.1, by show Option.map Prod.fst (g s) = _; rw [hp]; rfl, hm⟩

end K336

open K336 in
theorem OMA.solution : type_of% @OMA.S_mo_336535.main := by
  intro E _ d m n A B S
  constructor
  · rintro ⟨X, hX, hU⟩
    exact ⟨(pt_iff _ _).2 (fwd d A X S hU (fun k => (pt_iff _ _).1 (hX k).1)),
      (pt_iff _ _).2 (fwd d B X S hU (fun k => (pt_iff _ _).1 (hX k).2))⟩
  · rintro ⟨hA, hB⟩
    rw [pt_iff] at hA hB
    obtain ⟨gA, gAinj, gAmem⟩ := hA
    obtain ⟨gB, gBinj, gBmem⟩ := hB
    obtain ⟨c, hlt, hprop⟩ := kb (fun s => (gA s).map Prod.fst) (fun s => (gB s).map Prod.fst) d S
      (degbound d A S gA gAinj gAmem) (degbound d B S gB gBinj gBmem)
    refine ⟨fun k => S.filter (fun s => c s = k.val), fun k => ⟨(pt_iff _ _).2 ?_, (pt_iff _ _).2 ?_⟩, ?_⟩
    · exact colclass d A S gA gAmem c (fun s => (gB s).map Prod.fst) hprop k.val
    · exact colclass d B S gB gBmem c (fun s => (gA s).map Prod.fst)
        (fun s hs t ht hst hc => (hprop s hs t ht hst hc).symm) k.val
    · ext s
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_filter]
      constructor
      · rintro ⟨k, hs, _⟩
        exact hs
      · intro hs
        exact ⟨⟨c s, hlt s hs⟩, hs, rfl⟩
