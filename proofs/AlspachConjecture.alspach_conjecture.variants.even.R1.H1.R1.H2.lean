import OMAReductions.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H1_R1

-- Step AlspachConjecture.alspach_conjecture.variants.even.R1.H1.R1.H2: hypothesis H2 of reduction AlspachConjecture.alspach_conjecture.variants.even.R1.H1.R1
-- Credit: @circular-reference-101

namespace AlspachH2

variable {V : Type*} [DecidableEq V]

theorem isChain_of_zip {R : V → V → Prop} : ∀ (a : List V), (∀ p ∈ a.zip a.tail, R p.1 p.2) → a.IsChain R
  | [], _ => .nil
  | [_], _ => .singleton _
  | x :: y :: r, h => by
    refine List.IsChain.cons_cons (h (x, y) (by simp)) (isChain_of_zip (y :: r) ?_)
    intro p hp
    apply h p
    simp only [List.tail_cons, List.zip_cons_cons, List.mem_cons]
    exact Or.inr (by simpa using hp)

theorem zipWith_append_single {α β γ : Type*} (f : α → β → γ) (x : α) :
    ∀ (a : List α) (b : List β), a.length = b.length → List.zipWith f (a ++ [x]) b = List.zipWith f a b
  | [], [], _ => rfl
  | _ :: a, _ :: b, h => by
    simp only [List.cons_append, List.zipWith_cons_cons]
    rw [zipWith_append_single f x a b (by simpa using h)]

theorem exists_cycle (G : SimpleGraph V) (l : List V) (hl : 3 ≤ l.length) (hnd : l.Nodup)
    (hadj : ∀ p ∈ l.zip (l.rotate 1), G.Adj p.1 p.2)
    (hend : ((l.zip (l.rotate 1)).map fun p => s(p.1, p.2)).Nodup) :
    ∃ c : SimpleGraph.Cycle G, c.edges = (l.zip (l.rotate 1)).map (fun p => s(p.1, p.2)) ∧
      c.length = l.length := by
  obtain ⟨v, t, rfl⟩ : ∃ v t, l = v :: t := by
    cases l with
    | nil => simp at hl
    | cons v t => exact ⟨v, t, rfl⟩
  have hrot : (v :: t).rotate 1 = t ++ [v] := by simp
  rw [hrot] at hadj hend ⊢
  set s := v :: t ++ [v] with hs
  have hne : s ≠ [] := by simp [hs]
  have hzip : s.zip s.tail = (v :: t).zip (t ++ [v]) := by
    rw [hs]
    show List.zipWith Prod.mk ((v :: t) ++ [v]) (t ++ [v]) = _
    rw [zipWith_append_single _ _ _ _ (by simp)]
    rfl
  have hchain : s.IsChain G.Adj := isChain_of_zip s (by rw [hzip]; exact hadj)
  have hhead : s.head hne = v := by simp [hs]
  have hlast : s.getLast hne = v := by simp [hs]
  let w : G.Walk v v := (SimpleGraph.Walk.ofSupport s hne hchain).copy hhead hlast
  have hsupp : w.support = s := by simp [w]
  have hedges : w.edges = ((v :: t).zip (t ++ [v])).map (fun p => s(p.1, p.2)) := by
    rw [SimpleGraph.Walk.edges_eq_zipWith_support, hsupp, ← hzip, List.map_zip_eq_zipWith]
    rfl
  have hlen : w.length = (v :: t).length := by
    simp [w, hs]
  refine ⟨⟨v, w, ?_⟩, hedges, hlen⟩
  rw [SimpleGraph.Walk.isCycle_def]
  refine ⟨⟨by rw [hedges]; exact hend⟩, ?_, ?_⟩
  · intro h
    have : w.length = 0 := by rw [h]; rfl
    have h2 := hlen
    simp at hl h2; omega
  · rw [hsupp, hs]
    simp only [List.cons_append, List.tail_cons]
    exact (List.perm_append_singleton v t).nodup_iff.mpr hnd


theorem countP_le_count {α β : Type*} [DecidableEq β] (f : α → List β) (e : β)
    (p : α → Bool) (hp : ∀ a, p a = true → e ∈ f a) :
    ∀ Cs : List α, Cs.countP p ≤ (Cs.flatMap f).count e
  | [] => by simp
  | c :: Cs => by
    rw [List.countP_cons, List.flatMap_cons, List.count_append]
    have ih := countP_le_count f e p hp Cs
    by_cases h : p c = true
    · have := List.count_pos_iff.mpr (hp c h)
      simp only [h, if_true]; omega
    · simp only [h]; simp; omega

theorem exists_cycles (G : SimpleGraph V) (E : List V → List (Sym2 V))
    (P : List V → Prop)
    (hP : ∀ l, P l → ∃ c : SimpleGraph.Cycle G, c.edges = E l ∧ c.length = l.length) :
    ∀ L : List (List V), (∀ l ∈ L, P l) →
      ∃ Cs : List (SimpleGraph.Cycle G), Cs.map SimpleGraph.Cycle.edges = L.map E ∧
        Cs.map SimpleGraph.Cycle.length = L.map List.length
  | [], _ => ⟨[], rfl, rfl⟩
  | l :: L, h => by
    obtain ⟨c, hc1, hc2⟩ := hP l (h l (by simp))
    obtain ⟨Cs, h1, h2⟩ := exists_cycles G E P hP L (fun l' hl' => h l' (by simp [hl']))
    exact ⟨c :: Cs, by simp [hc1, h1], by simp [hc2, h2]⟩

end AlspachH2

open AlspachH2 in
theorem OMA.solution : OMA.R_AlspachConjecture_alspach_conjecture_variants_even_R1_H1_R1.H2 := by
  intro n L hL G
  obtain ⟨hcyc, hnd, hcov⟩ := hL
  set E : List (Fin n) → List (Sym2 (Fin n)) :=
    fun l => (l.zip (l.rotate 1)).map fun p => s(p.1, p.2) with hE
  have hndE : ∀ l ∈ L, (E l).Nodup := (List.nodup_flatMap.mp hnd).1
  obtain ⟨Cs, hCe, hCl⟩ := exists_cycles G E (fun l => l ∈ L) (fun l hl =>
    exists_cycle G l (hcyc l hl).1 (hcyc l hl).2.1 (fun p hp => (hcyc l hl).2.2 p hp)
      (hndE l hl)) L (fun l hl => hl)
  have hflat : Cs.flatMap SimpleGraph.Cycle.edges = L.flatMap E := by
    rw [List.flatMap_def, List.flatMap_def, hCe]
  refine ⟨(Cs : Multiset (SimpleGraph.Cycle G)), ?_, ?_⟩
  · intro e he
    rw [← Multiset.countP_eq_card_filter, Multiset.coe_countP]
    have hmem : e ∈ L.flatMap E := by
      rw [SimpleGraph.mem_edgeFinset] at he
      induction e using Sym2.ind with
      | h a b => exact hcov a b he
    have hle := countP_le_count SimpleGraph.Cycle.edges e _ (fun c h => of_decide_eq_true h) Cs
    rw [hflat] at hle
    have h1 : (L.flatMap E).count e ≤ 1 := List.nodup_iff_count_le_one.mp hnd e
    have hpos : 0 < Cs.countP (fun c => decide (e ∈ c.edges)) := by
      rw [← hflat, List.mem_flatMap] at hmem
      obtain ⟨c, hc, hec⟩ := hmem
      exact List.countP_pos_iff.mpr ⟨c, hc, by simpa using hec⟩
    omega
  · simp only [AlspachConjecture.lengths, Multiset.map_coe, hCl]
