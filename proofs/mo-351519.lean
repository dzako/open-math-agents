import OMAStatements.S_mo_351519
import Mathlib

namespace OMA.S_mo_351519_proof

open OMA.S_mo_351519

/-! ### Part 3: the scan budget. -/

theorem scan_le : ∀ (L : ℕ) (xs : List Edge), xs.length ≤ L →
    scanBudget xs ≤ xs.length * (xs.length + 1) := by
  intro L
  induction L with
  | zero =>
    intro xs h
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [scanBudget]
  | succ L ih =>
    intro xs h
    match xs with
    | [] => simp [scanBudget]
    | e :: es =>
      rw [scanBudget]
      have h1 : (remainder e es).length ≤ es.length := List.length_filter_le _ _
      have h2 := ih (remainder e es) (by simp at h; omega)
      simp only [List.length_cons]
      have : (remainder e es).length * ((remainder e es).length + 1) ≤
          es.length * (es.length + 1) := Nat.mul_le_mul h1 (by omega)
      nlinarith

/-! ### Part 2: the greedy plan is a minimum cover. -/

theorem chosen_covers (e : Edge) (es : List Edge) (hp : (e :: es).Pairwise Precedes)
    (f : Edge) (hf : f ∈ e :: es) (hr : f ∉ remainder e es) :
    (chosen e es = Sum.inl e.1 ∧ f.1 = e.1) ∨ (chosen e es = Sum.inr e.2 ∧ f.2 = e.2) := by
  have hrem : f.1 = e.1 ∨ f.2 = e.2 := by
    rcases List.mem_cons.1 hf with rfl | hf'
    · left; rfl
    · by_contra hc
      push Not at hc
      apply hr
      simp only [remainder, List.mem_filter, decide_eq_true_eq]
      exact ⟨hf', hc.1, hc.2⟩
  unfold chosen
  split_ifs with hany
  · left
    refine ⟨rfl, ?_⟩
    rcases hrem with h | h
    · exact h
    · by_contra hne
      obtain ⟨g, hg, hg'⟩ := List.any_eq_true.1 hany
      simp only [decide_eq_true_eq] at hg'
      rw [List.pairwise_cons] at hp
      have hfes : f ∈ es := by
        rcases List.mem_cons.1 hf with rfl | hf'
        · exact absurd rfl hne
        · exact hf'
      have hef := hp.1 f hfes
      have heg := hp.1 g hg
      have hsym : es.Pairwise (fun a b => Precedes a b ∨ Precedes b a) :=
        hp.2.imp (fun h => Or.inl h)
      have hfg : f ≠ g := by
        intro hfg; subst hfg; exact hne hg'.1
      have hS : Std.Symm (fun a b : Edge => Precedes a b ∨ Precedes b a) := ⟨fun a b h => h.symm⟩
      have := hsym.forall hfes hg hfg
      unfold Precedes at this hef heg
      rcases this with h1 | h1 <;> omega
  · right
    refine ⟨rfl, ?_⟩
    rcases hrem with h | h
    · by_contra hne
      apply hany
      rw [List.any_eq_true]
      rcases List.mem_cons.1 hf with rfl | hf'
      · exact absurd rfl hne
      · exact ⟨f, hf', by simp [h, hne]⟩
    · exact h

theorem solve_cons (e : Edge) (es : List Edge) :
    solve (e :: es) = (insert (chosen e es) (solve (remainder e es)).1,
      e :: (solve (remainder e es)).2) := by
  rw [solve]

theorem solve_covers : ∀ (L : ℕ) (xs : List Edge), xs.length ≤ L → xs.Pairwise Precedes →
    Covers (solve xs).1 xs := by
  intro L
  induction L with
  | zero =>
    intro xs h _
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; intro e he; simp at he
  | succ L ih =>
    intro xs h hp
    match xs with
    | [] => intro e he; simp at he
    | e :: es =>
      rw [solve_cons]
      have hrl : (remainder e es).length ≤ L := by
        have := List.length_filter_le (fun f => decide (f.1 ≠ e.1 ∧ f.2 ≠ e.2)) es
        simp at h; unfold remainder; omega
      have hrp : (remainder e es).Pairwise Precedes :=
        (List.pairwise_cons.1 hp).2.sublist List.filter_sublist
      have hc := ih _ hrl hrp
      intro f hf
      by_cases hfr : f ∈ remainder e es
      · rcases hc f hfr with h1 | h1
        · exact Or.inl (Finset.mem_insert_of_mem h1)
        · exact Or.inr (Finset.mem_insert_of_mem h1)
      · rcases chosen_covers e es hp f hf hfr with ⟨h1, h2⟩ | ⟨h1, h2⟩
        · left; rw [h2, ← h1]; exact Finset.mem_insert_self _ _
        · right; rw [h2, ← h1]; exact Finset.mem_insert_self _ _

theorem solve_le : ∀ (L : ℕ) (xs : List Edge), xs.length ≤ L → ∀ c : Finset Cut, Covers c xs →
    (solve xs).1.card ≤ c.card := by
  intro L
  induction L with
  | zero =>
    intro xs h c _
    have : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; simp [solve]
  | succ L ih =>
    intro xs h c hc
    match xs with
    | [] => simp [solve]
    | e :: es =>
      rw [solve_cons]
      have hrl : (remainder e es).length ≤ L := by
        have := List.length_filter_le (fun f => decide (f.1 ≠ e.1 ∧ f.2 ≠ e.2)) es
        simp at h; unfold remainder; omega
      let c' := (c.erase (Sum.inl e.1)).erase (Sum.inr e.2)
      have hc' : Covers c' (remainder e es) := by
        intro f hf
        simp only [remainder, List.mem_filter, decide_eq_true_eq] at hf
        rcases hc f (List.mem_cons_of_mem _ hf.1) with h1 | h1
        · left
          simp only [c', Finset.mem_erase]
          refine ⟨by simp, ?_, h1⟩
          intro heq; exact hf.2.1 (Sum.inl_injective heq)
        · right
          simp only [c', Finset.mem_erase]
          refine ⟨?_, by simp, h1⟩
          intro heq; exact hf.2.2 (Sum.inr_injective heq)
      have h1 := ih _ hrl c' hc'
      have h2 : c'.card + 1 ≤ c.card := by
        rcases hc e (List.mem_cons_self) with he | he
        · have a1 : (c.erase (Sum.inl e.1)).card + 1 = c.card := Finset.card_erase_add_one he
          have a2 : c'.card ≤ (c.erase (Sum.inl e.1)).card := Finset.card_erase_le
          omega
        · have hm : Sum.inr e.2 ∈ c.erase (Sum.inl e.1) := Finset.mem_erase.2 ⟨by simp, he⟩
          have a1 : c'.card + 1 = (c.erase (Sum.inl e.1)).card := Finset.card_erase_add_one hm
          have a2 : (c.erase (Sum.inl e.1)).card ≤ c.card := Finset.card_erase_le
          omega
      calc (insert (chosen e es) (solve (remainder e es)).1).card
          ≤ (solve (remainder e es)).1.card + 1 := Finset.card_insert_le _ _
        _ ≤ c.card := by omega

theorem plan_successful : ∀ {p ps} (g : Diagram p ps), successful g (plan g)
  | _, _, .nil _ => rfl
  | _, _, .cons es o _ t => ⟨solve_covers _ es le_rfl o, plan_successful t⟩

theorem plan_le : ∀ {p ps} (g : Diagram p ps) (cs : Plan), successful g cs →
    count (plan g) ≤ count cs
  | _, _, .nil _, cs, h => by simp [plan, count]
  | _, _, .cons es o _ t, [], h => h.elim
  | _, _, .cons es o _ t, c :: cs, h => by
    have h1 := solve_le _ es le_rfl c h.1
    have h2 := plan_le t cs h.2
    simp only [plan, count, List.map_cons, List.sum_cons] at h2 ⊢
    omega

theorem plan_minimum {p ps} (g : Diagram p ps) : Minimum g (count (plan g)) :=
  ⟨⟨plan g, plan_successful g, rfl⟩, fun _ ⟨cs, hcs, hk⟩ => hk ▸ plan_le g cs hcs⟩

/-! ### Part 1: the worst case. -/

theorem score_props : ∀ (bs : List ℕ) (a : ℕ),
    score a bs ≤ score (a + 1) bs ∧ score (a + 1) bs ≤ score a bs + 1 := by
  intro bs
  induction bs with
  | nil => intro a; simp [score]
  | cons b bs ih =>
    intro a
    simp only [score]
    by_cases hab : a + 1 ≤ b
    · have e1 : min a b = a := by omega
      have e2 : min (a + 1) b = a + 1 := by omega
      rw [e1, e2]
      have := ih (b - (a + 1))
      have e3 : b - (a + 1) + 1 = b - a := by omega
      rw [e3] at this
      constructor <;> omega
    · have e1 : min a b = b := by omega
      have e2 : min (a + 1) b = b := by omega
      rw [e1, e2]
      omega

theorem score_mono (bs : List ℕ) : ∀ a a', a ≤ a' → score a bs ≤ score a' bs := by
  intro a a' h
  induction a', h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih => exact ih.trans (score_props bs n).1

theorem score_lip (bs : List ℕ) (m : ℕ) : ∀ t, t ≤ m → score m bs ≤ score (m - t) bs + t := by
  intro t
  induction t with
  | zero => intro _; simp
  | succ t ih =>
    intro h
    have h1 := ih (by omega)
    have h2 := (score_props bs (m - (t + 1))).2
    have e : m - (t + 1) + 1 = m - t := by omega
    rw [e] at h2
    omega

def sizes (ps : List Population) : List ℕ := ps.map fun q => q.1 + q.2

def naiveVal : ∀ {p ps}, Diagram p ps → ℕ
  | _, _, .nil _ => 0
  | p, q :: _, .cons _ _ _ t => min p.1 q.2 + naiveVal t

def naivePlan : ∀ {p ps}, Diagram p ps → Plan
  | _, _, .nil _ => []
  | p, q :: _, .cons _ _ _ t =>
    (if p.1 ≤ q.2 then (Finset.range p.1).image Sum.inl else (Finset.range q.2).image Sum.inr)
      :: naivePlan t

theorem naive_ok : ∀ {p ps} (g : Diagram p ps),
    successful g (naivePlan g) ∧ count (naivePlan g) = naiveVal g
  | _, _, .nil _ => ⟨rfl, rfl⟩
  | p, q :: _, .cons es o w t => by
    obtain ⟨h1, h2⟩ := naive_ok t
    refine ⟨⟨?_, h1⟩, ?_⟩
    · intro e he
      have := w e he
      split_ifs
      · left; simp [this.1]
      · right; simp [this.2]
    · simp only [naivePlan, naiveVal, count, List.map_cons, List.sum_cons] at h2 ⊢
      rw [h2]
      split_ifs with h
      · rw [Finset.card_image_of_injective _ Sum.inl_injective, Finset.card_range]; omega
      · rw [Finset.card_image_of_injective _ Sum.inr_injective, Finset.card_range]; omega

theorem naive_le_score : ∀ {p ps} (g : Diagram p ps), naiveVal g ≤ score p.1 (sizes ps)
  | _, _, .nil _ => by simp [naiveVal, score, sizes]
  | p, q :: ps, .cons _ _ _ t => by
    have ih := naive_le_score t
    simp only [naiveVal, sizes, List.map_cons, score] at ih ⊢
    change naiveVal t ≤ score q.1 (sizes ps) at ih
    change min p.1 q.2 + naiveVal t ≤ min p.1 (q.1 + q.2) + score (q.1 + q.2 - min p.1 (q.1 + q.2)) (sizes ps)
    by_cases hu : q.2 ≤ min p.1 (q.1 + q.2)
    · have e1 : min p.1 q.2 = q.2 := by omega
      have hl := score_lip (sizes ps) q.1 (min p.1 (q.1 + q.2) - q.2) (by omega)
      have e2 : q.1 - (min p.1 (q.1 + q.2) - q.2) = q.1 + q.2 - min p.1 (q.1 + q.2) := by omega
      rw [e2] at hl
      omega
    · have e1 : min p.1 q.2 = p.1 := by omega
      have e3 : min p.1 (q.1 + q.2) = p.1 := by omega
      have hm := score_mono (sizes ps) q.1 (q.1 + q.2 - min p.1 (q.1 + q.2)) (by omega)
      omega

def diagEdges (m : ℕ) : List Edge := (List.range m).map fun i => (i, i)

theorem diag_pairwise (m : ℕ) : (diagEdges m).Pairwise Precedes := by
  unfold diagEdges
  rw [List.pairwise_map]
  refine List.Pairwise.imp ?_ (List.pairwise_lt_range (n := m))
  intro a b h
  exact ⟨h.le, h.le⟩

/-- In a diagonal diagram, every cover of a strip has at least as many cuts as edges. -/
theorem diag_cover_card (m : ℕ) (c : Finset Cut) (h : Covers c (diagEdges m)) : m ≤ c.card := by
  classical
  let f : ℕ → Cut := fun i => if Sum.inl i ∈ c then Sum.inl i else Sum.inr i
  have hf : ∀ i ∈ Finset.range m, f i ∈ c := by
    intro i hi
    have := h (i, i) (by simp [diagEdges]; exact Finset.mem_range.1 hi)
    simp only [f]
    split_ifs with h1
    · exact h1
    · rcases this with h2 | h2
      · exact absurd h2 h1
      · exact h2
  have hinj : Set.InjOn f (Finset.range m) := by
    intro i _ j _ hij
    simp only [f] at hij
    split_ifs at hij <;> simp_all
  have := Finset.card_le_card_of_injOn f hf hinj
  simpa using this

theorem build_ex : ∀ (ns : List ℕ) (a u : ℕ), ∃ ps : List Population, sizes ps = ns ∧
    ∃ g : Diagram (a, u) ps, naiveVal g = score a ns ∧
      ∀ cs, successful g cs → score a ns ≤ count cs := by
  intro ns
  induction ns with
  | nil =>
    intro a u
    refine ⟨[], rfl, .nil _, by simp [naiveVal, score], fun cs _ => by simp [score]⟩
  | cons b bs ih =>
    intro a u
    obtain ⟨ps', hs, g', hv, hlow⟩ := ih (b - min a b) (min a b)
    have hw : ∀ e ∈ diagEdges (min a b), e.1 < (a, u).1 ∧ e.2 < (b - min a b, min a b).2 := by
      intro e he
      simp only [diagEdges, List.mem_map, List.mem_range] at he
      obtain ⟨i, hi, rfl⟩ := he
      simp only
      omega
    refine ⟨(b - min a b, min a b) :: ps', ?_, .cons (diagEdges (min a b)) (diag_pairwise _) hw g',
      ?_, ?_⟩
    · simp only [sizes, List.map_cons] at hs ⊢
      rw [hs]; congr 1; omega
    · simp only [naiveVal, score]
      rw [hv]
      congr 1
      omega
    · intro cs hcs
      match cs, hcs with
      | c :: cs', hcs' =>
        have h1 := diag_cover_card _ c hcs'.1
        have h2 := hlow cs' hcs'.2
        unfold count at h2 ⊢
        simp only [score, List.map_cons, List.sum_cons]
        omega

end OMA.S_mo_351519_proof

open OMA.S_mo_351519_proof OMA.S_mo_351519 in
theorem OMA.solution : type_of% @OMA.S_mo_351519.main := by
  refine ⟨fun n ns => ⟨?_, ?_⟩, fun g => ⟨plan_successful g, plan_minimum g⟩,
    fun xs => scan_le _ xs le_rfl⟩
  · obtain ⟨ps, hs, g, hv, hlow⟩ := build_ex ns n 0
    refine ⟨(n, 0), ps, by simp, hs, g, ⟨⟨naivePlan g, (naive_ok g).1, ?_⟩, ?_⟩⟩
    · rw [(naive_ok g).2, hv]
    · rintro k ⟨cs, hcs, rfl⟩
      exact hlow cs hcs
  · rintro k ⟨p, ps, hn, hns, g, hk⟩
    obtain ⟨h1, h2⟩ := naive_ok g
    have hle : k ≤ naiveVal g := by
      rw [← h2]; exact hk.2 ⟨_, h1, rfl⟩
    have h3 := naive_le_score g
    have h4 := score_mono (sizes ps) p.1 n (by omega)
    have h5 : sizes ps = ns := hns
    rw [h5] at h3 h4
    omega
