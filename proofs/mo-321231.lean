import OMAStatements.S_mo_321231
import Mathlib

namespace R321231

open OMA.S_mo_321231

abbrev T := List Bool

instance : PartialOrder T where
  le p q := List.IsPrefix q p
  lt p q := List.IsPrefix q p ∧ ¬ List.IsPrefix p q
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_refl p := List.prefix_refl p
  le_trans p q r h1 h2 := List.IsPrefix.trans h2 h1
  le_antisymm p q h1 h2 := List.IsPrefix.eq_of_length h2 (le_antisymm h2.length_le h1.length_le)


def cone (s : T) : Set T := {p | List.IsPrefix s p}

lemma comparable {a b c : List Bool} (ha : List.IsPrefix a c) (hb : List.IsPrefix b c) :
    List.IsPrefix a b ∨ List.IsPrefix b a := by
  rcases le_total a.length b.length with h | h
  · exact Or.inl (List.prefix_of_prefix_length_le ha hb h)
  · exact Or.inr (List.prefix_of_prefix_length_le hb ha h)

lemma cone_reg (s : T) : dn (cone s) = cone s := by
  ext p
  constructor
  · intro hp
    obtain ⟨r, hr, hrs⟩ := hp p le_rfl
    rcases comparable (show List.IsPrefix (p : List Bool) r from hr) hrs with h | h
    · rcases h with ⟨t, rfl⟩
      cases t with
      | nil =>
        show List.IsPrefix ((p : List Bool) ++ []) p
        rw [List.append_nil]
      | cons b rest =>
        exfalso
        obtain ⟨r', hr', hrs'⟩ := hp (p ++ [!b]) (show List.IsPrefix (p : List Bool) (p ++ [!b]) from
          List.prefix_append _ _)
        have h1 : List.IsPrefix ((p : List Bool) ++ [!b]) r' := hr'
        have h2 : List.IsPrefix ((p : List Bool) ++ b :: rest) r' := hrs'
        rcases comparable h1 h2 with h3 | h3
        · rw [List.prefix_append_right_inj] at h3
          simp at h3
        · rw [List.prefix_append_right_inj] at h3
          simp at h3
    · exact h
  · intro hp q hq
    exact ⟨q, le_rfl, List.IsPrefix.trans hp hq⟩

lemma dn_mono {U V : Set T} (h : U ⊆ V) : dn U ⊆ dn V := by
  intro p hp q hq
  obtain ⟨r, hr, hrU⟩ := hp q hq
  exact ⟨r, hr, h hrU⟩

lemma dn_empty : dn (∅ : Set T) = ∅ := by
  ext p
  simp only [dn, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨p, le_rfl, fun ⟨r, _, hr⟩ => hr⟩

lemma dn_empty_unit : dn (∅ : Set Unit) = ∅ := by
  ext p
  simp only [dn, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false, not_forall]
  exact ⟨p, le_rfl, fun ⟨r, _, hr⟩ => hr⟩

lemma disj (s : T) (a b : Bool) (hab : a ≠ b) :
    cone ((s : List Bool) ++ [a]) ∩ cone ((s : List Bool) ++ [b]) = ∅ := by
  ext p
  simp only [cone, Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_empty_iff_false, iff_false,
    not_and]
  intro h1 h2
  rcases comparable h1 h2 with h3 | h3
  · rw [List.prefix_append_right_inj] at h3; simp at h3; exact hab h3
  · rw [List.prefix_append_right_inj] at h3; simp at h3; exact hab h3.symm

lemma split (s : T) : dn (cone ((s : List Bool) ++ [false]) ∪ cone ((s : List Bool) ++ [true]))
    = cone s := by
  apply Set.Subset.antisymm
  · rw [← cone_reg s]
    apply dn_mono
    rintro p (hp | hp)
    · exact List.IsPrefix.trans (List.prefix_append _ _) hp
    · exact List.IsPrefix.trans (List.prefix_append _ _) hp
  · intro p hp q hq
    have hsq : List.IsPrefix (s : List Bool) q := List.IsPrefix.trans hp hq
    rcases hsq with ⟨t, ht⟩
    cases t with
    | nil =>
      refine ⟨(s : List Bool) ++ [false], ?_, Or.inl (List.prefix_refl _)⟩
      show List.IsPrefix (q : List Bool) ((s : List Bool) ++ [false])
      rw [← ht, List.append_nil]
      exact List.prefix_append _ _
    | cons b rest =>
      refine ⟨q, le_rfl, ?_⟩
      have : List.IsPrefix ((s : List Bool) ++ [b]) q := by
        rw [← ht]; exact ⟨rest, by simp⟩
      cases b
      · exact Or.inl this
      · exact Or.inr this

lemma unit_cases (V : Reg Unit) : V.val = ∅ ∨ V.val = Set.univ := by
  by_cases h : () ∈ V.val
  · right; ext x; cases x; simp [h]
  · left; ext x; cases x; simp [h]

lemma no_point (φ : Inv Unit T) : False := by
  classical
  let C : T → Reg T := fun s => ⟨cone s, cone_reg s⟩
  let top : Reg T → Prop := fun U => (φ.obj U).val = Set.univ
  let botR : Reg T := ⟨∅, dn_empty⟩
  have hbot : (φ.obj botR).val = ∅ := by
    have := φ.join ∅ botR (by simp [botR, dn_empty])
    rw [this]
    simpa using dn_empty_unit
  have hdisj : ∀ (s : T) (a b : Bool), a ≠ b →
      ¬ (top (C ((s : List Bool) ++ [a])) ∧ top (C ((s : List Bool) ++ [b]))) := by
    rintro s a b hab ⟨h1, h2⟩
    have hm := φ.meet (C ((s : List Bool) ++ [a])) (C ((s : List Bool) ++ [b])) botR
      (by simp only [botR, C]; rw [disj s a b hab])
    rw [hbot, h1, h2, Set.univ_inter] at hm
    exact Set.empty_ne_univ hm
  have hsplit : ∀ s : T, top (C s) →
      top (C ((s : List Bool) ++ [false])) ∨ top (C ((s : List Bool) ++ [true])) := by
    intro s hs
    have hU : (⋃ U ∈ ({C (s ++ [false]), C (s ++ [true])} : Set (Reg T)), U.val) =
        cone (s ++ [false]) ∪ cone (s ++ [true]) := by
      rw [Set.biUnion_insert, Set.biUnion_singleton]
    have hj := φ.join ({C (s ++ [false]), C (s ++ [true])} : Set (Reg T)) (C s) (by
      rw [hU]; exact (split s).symm)
    rw [Set.biUnion_insert, Set.biUnion_singleton] at hj
    have hs' : (φ.obj (C s)).val = Set.univ := hs
    rw [hs'] at hj
    by_contra hneg
    push Not at hneg
    rcases unit_cases (φ.obj (C ((s : List Bool) ++ [false]))) with h0 | h0
    · rcases unit_cases (φ.obj (C ((s : List Bool) ++ [true]))) with h1 | h1
      · rw [h0, h1, Set.empty_union, dn_empty_unit] at hj
        exact Set.empty_ne_univ hj.symm
      · exact hneg.2 h1
    · exact hneg.1 h0
  let bit : T → Bool := fun s => if top (C ((s : List Bool) ++ [false])) then false else true
  let br : ℕ → T := fun n => Nat.rec ([] : List Bool) (fun _ s => (s : List Bool) ++ [bit s]) n
  have hbr_succ : ∀ n, br (n + 1) = ((br n : List Bool) ++ [bit (br n)]) := fun n => rfl
  have hbr_len : ∀ n, (br n : List Bool).length = n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih => rw [hbr_succ]; simp [ih]
  have hbr_top : ∀ n, top (C (br n)) := by
    intro n
    induction n with
    | zero =>
      show (φ.obj (C [])).val = Set.univ
      apply φ.top
      ext p
      simp [C, cone]
    | succ n ih =>
      rw [hbr_succ]
      rcases hsplit (br n) ih with h | h
      · have hb : bit (br n) = false := if_pos h
        rw [hb]; exact h
      · by_cases h' : top (C ((br n : List Bool) ++ [false]))
        · have hb : bit (br n) = false := if_pos h'
          rw [hb]; exact h'
        · have hb : bit (br n) = true := if_neg h'
          rw [hb]; exact h
  let sib : ℕ → T := fun n => ((br n : List Bool) ++ [!(bit (br n))])
  have hclaim : ∀ q : List Bool, q = (br q.length : List Bool) ∨
      ∃ n, List.IsPrefix (sib n : List Bool) q := by
    intro q
    induction q using List.reverseRecOn with
    | nil => left; rfl
    | append_singleton q b ih =>
      rcases ih with h | ⟨n, hn⟩
      · by_cases hb : b = bit (br q.length)
        · left
          rw [List.length_append, List.length_singleton, hbr_succ, hb, ← h]
        · right
          refine ⟨q.length, ?_⟩
          have : b = !(bit (br q.length)) := by
            rcases Bool.eq_false_or_eq_true (bit (br q.length)) with h2 | h2 <;>
              rw [h2] at hb ⊢ <;> cases b <;> simp at hb ⊢
          show List.IsPrefix ((br q.length : List Bool) ++ [!(bit (br q.length))]) (q ++ [b])
          (rw [this, ← h]) <;> exact List.prefix_refl _
      · right
        exact ⟨n, List.IsPrefix.trans hn (List.prefix_append _ _)⟩
  let S : Set (Reg T) := Set.range (fun n => C (sib n))
  have hdense : (⊤ : Set T) = dn (⋃ U ∈ S, U.val) := by
    ext p
    simp only [Set.top_eq_univ, Set.mem_univ, true_iff]
    intro q _
    rcases hclaim q with h | ⟨n, hn⟩
    · refine ⟨sib q.length, ?_, ?_⟩
      · show List.IsPrefix q ((br q.length) ++ [!(bit (br q.length))])
        have e : br q.length = q := h.symm
        rw [e]
        exact List.prefix_append _ _
      · simp only [S, Set.mem_iUnion, Set.mem_range]
        exact ⟨C (sib q.length), ⟨q.length, rfl⟩, List.prefix_refl _⟩
    · refine ⟨q, le_rfl, ?_⟩
      simp only [S, Set.mem_iUnion, Set.mem_range]
      exact ⟨C (sib n), ⟨n, rfl⟩, hn⟩
  let topR : Reg T := ⟨Set.univ, by
    ext p; simp only [dn, Set.mem_setOf_eq, Set.mem_univ, iff_true]
    intro q _; exact ⟨q, le_rfl, trivial⟩⟩
  have hj := φ.join S topR hdense
  have htop : (φ.obj topR).val = Set.univ := φ.top topR rfl
  rw [htop] at hj
  have hne : (⋃ U ∈ S, (φ.obj U).val).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty] at hemp
    rw [hemp, dn_empty_unit] at hj
    exact Set.empty_ne_univ hj.symm
  obtain ⟨u, hu⟩ := hne
  simp only [Set.mem_iUnion, S, Set.mem_range] at hu
  obtain ⟨U, ⟨n, rfl⟩, hun⟩ := hu
  have htsib : top (C (sib n)) := by
    rcases unit_cases (φ.obj (C (sib n))) with h | h
    · rw [h] at hun; exact absurd hun (Set.notMem_empty _)
    · exact h
  have htbr : top (C (br (n + 1))) := hbr_top (n + 1)
  rw [hbr_succ] at htbr
  apply hdisj (br n) (bit (br n)) (!(bit (br n))) (by cases bit (br n) <;> simp)
  exact ⟨htbr, htsib⟩

end R321231

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321231.main) := by
  rintro ⟨F, -, -⟩
  exact R321231.no_point (F (OrderHom.const Unit ([] : R321231.T)))
