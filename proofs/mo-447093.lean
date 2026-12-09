import OMAStatements.S_mo_447093
import Mathlib

open OMA.S_mo_447093

namespace OMA.P447093

theorem nil_mem (T : FBT) : [] ∈ T.nodes := by
  cases T <;> simp [FBT.nodes]

theorem dropLast_mem : ∀ (T : FBT) (v : List Bool), v ∈ T.nodes → v.dropLast ∈ T.nodes
  | .leaf, v, h => by
    simp [FBT.nodes] at h
    subst h
    simp [FBT.nodes]
  | .node l r, v, h => by
    simp only [FBT.nodes, Finset.mem_insert, Finset.mem_union, Finset.mem_image] at h ⊢
    rcases h with rfl | ⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩
    · left; rfl
    · rcases w with _ | ⟨a, w'⟩
      · left; rfl
      · right; left
        exact ⟨(a :: w').dropLast, dropLast_mem l _ hw, by simp⟩
    · rcases w with _ | ⟨a, w'⟩
      · left; rfl
      · right; right
        exact ⟨(a :: w').dropLast, dropLast_mem r _ hw, by simp⟩

theorem child_iff : ∀ (T : FBT) (v : List Bool),
    (v ++ [false] ∈ T.nodes ↔ v ++ [true] ∈ T.nodes)
  | .leaf, v => by simp [FBT.nodes]
  | .node l r, v => by
    cases v with
    | nil => simp [FBT.nodes, nil_mem]
    | cons a w =>
      cases a
      · simp [FBT.nodes, child_iff l w]
      · simp [FBT.nodes, child_iff r w]

def inner (T : FBT) : Finset (List Bool) := T.nodes.filter (fun v => v ++ [false] ∈ T.nodes)

theorem inner_node (l r : FBT) : inner (.node l r) =
    insert [] ((inner l).image (List.cons false) ∪ (inner r).image (List.cons true)) := by
  ext v
  cases v with
  | nil => simp [inner, FBT.nodes, nil_mem]
  | cons a w => cases a <;> simp [inner, FBT.nodes]

theorem card_inner : ∀ T : FBT, (inner T).card = T.internal
  | .leaf => by
    simp [inner, FBT.nodes, FBT.internal]
  | .node l r => by
    rw [inner_node, Finset.card_insert_of_notMem (by simp), Finset.card_union_of_disjoint,
      Finset.card_image_of_injective _ (List.cons_injective),
      Finset.card_image_of_injective _ (List.cons_injective), card_inner l, card_inner r]
    · simp [FBT.internal]
    · rw [Finset.disjoint_left]
      intro x hx hy
      simp only [Finset.mem_image] at hx hy
      obtain ⟨a, _, rfl⟩ := hx
      obtain ⟨b, _, hb⟩ := hy
      simp at hb

def top (C : Finset (List Bool)) (v : List Bool) : List Bool :=
  if h : v = [] then [] else if v.dropLast ∈ C then v else top C v.dropLast
termination_by v.length
decreasing_by
  rw [List.length_dropLast]
  have := List.length_pos_of_ne_nil h
  omega

theorem top_nil (C : Finset (List Bool)) : top C [] = [] := by
  rw [top]; simp

theorem top_of_mem (C : Finset (List Bool)) (v : List Bool) (hv : v ≠ []) (h : v.dropLast ∈ C) :
    top C v = v := by
  rw [top]; simp [hv, h]

theorem top_of_notMem (C : Finset (List Bool)) (v : List Bool) (hv : v ≠ [])
    (h : v.dropLast ∉ C) : top C v = top C v.dropLast := by
  rw [top]; simp [hv, h]

theorem top_child (C : Finset (List Bool)) (v : List Bool) (b : Bool) :
    top C (v ++ [b]) = if v ∈ C then v ++ [b] else top C v := by
  split_ifs with h
  · exact top_of_mem C _ (by simp) (by simpa using h)
  · rw [top_of_notMem C _ (by simp) (by simpa using h)]
    simp

/-- properties of `top` by strong induction on the length -/
theorem top_props (C : Finset (List Bool)) : ∀ n, ∀ v : List Bool, v.length = n →
    top C v <+: v ∧ (top C v = [] ∨ (top C v).dropLast ∈ C) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hv
    by_cases h0 : v = []
    · subst h0; simp [top_nil]
    by_cases h1 : v.dropLast ∈ C
    · rw [top_of_mem C v h0 h1]
      exact ⟨List.prefix_refl v, Or.inr h1⟩
    · rw [top_of_notMem C v h0 h1]
      have hlen : v.dropLast.length < n := by
        rw [List.length_dropLast]
        have := List.length_pos_of_ne_nil h0
        omega
      obtain ⟨hp, hs⟩ := ih _ hlen v.dropLast rfl
      exact ⟨hp.trans (List.dropLast_prefix v), hs⟩

theorem top_prefix (C : Finset (List Bool)) (v : List Bool) : top C v <+: v :=
  (top_props C _ v rfl).1

theorem top_start (C : Finset (List Bool)) (v : List Bool) :
    top C v = [] ∨ (top C v).dropLast ∈ C :=
  (top_props C _ v rfl).2

theorem top_top (C : Finset (List Bool)) (v : List Bool) : top C (top C v) = top C v := by
  rcases top_start C v with h | h
  · rw [h, top_nil]
  · by_cases h0 : top C v = []
    · rw [h0, top_nil]
    · exact top_of_mem C _ h0 h

theorem take_mem (T : FBT) : ∀ (k : ℕ) (w : List Bool), w ∈ T.nodes → (w.take k) ∈ T.nodes := by
  intro k w hw
  induction w using List.reverseRecOn generalizing k with
  | nil => simpa using hw
  | append_singleton w b ih =>
    have hw' : w ∈ T.nodes := by simpa using dropLast_mem T _ hw
    by_cases hk : k ≤ w.length
    · rw [List.take_append_of_le_length hk]
      exact ih k hw'
    · push Not at hk
      rw [List.take_of_length_le (by simp; omega)]
      exact hw

theorem top_mem (T : FBT) (C : Finset (List Bool)) (v : List Bool) (hv : v ∈ T.nodes) :
    top C v ∈ T.nodes := by
  rw [List.prefix_iff_eq_take.mp (top_prefix C v)]
  exact take_mem T _ v hv

theorem top_ne_child (C : Finset (List Bool)) (v : List Bool) (b : Bool) :
    v ++ [b] ≠ top C v := by
  intro h
  have := (top_prefix C v).length_le
  rw [← h] at this
  simp at this

theorem ne_nil_of_ne_top (C : Finset (List Bool)) (v : List Bool) (h : v ≠ top C v) :
    v ≠ [] ∧ v.dropLast ∉ C := by
  have h0 : v ≠ [] := by rintro rfl; exact h (top_nil C).symm
  refine ⟨h0, fun h1 => h (top_of_mem C v h0 h1).symm⟩

def fib (T : FBT) (C : Finset (List Bool)) (v : List Bool) : Finset (List Bool) :=
  T.nodes.filter (fun w => top C w = top C v)

def psi (T : FBT) (C : Finset (List Bool)) : Finpartition T.nodes where
  parts := T.nodes.image (fib T C)
  supIndep := by
    rw [Finset.supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe] at ha hb
    obtain ⟨x, hx, rfl⟩ := ha
    obtain ⟨y, hy, rfl⟩ := hb
    simp only [Function.onFun, id]
    rw [Finset.disjoint_left]
    intro w h1 h2
    simp only [fib, Finset.mem_filter] at h1 h2
    apply hab
    ext z
    simp only [fib, Finset.mem_filter]
    rw [← h1.2, h2.2]
  sup_parts := by
    rw [Finset.sup_image]
    ext w
    simp only [Finset.mem_sup, Function.comp_apply, id, fib, Finset.mem_filter]
    constructor
    · rintro ⟨v, _, hw, _⟩
      exact hw
    · intro hw
      exact ⟨w, hw, hw, rfl⟩
  bot_notMem := by
    intro h
    obtain ⟨v, hv, he⟩ := Finset.mem_image.mp h
    have : v ∈ fib T C v := by simp [fib, hv]
    rw [he] at this
    simp at this

theorem psi_part (T : FBT) (C : Finset (List Bool)) (v : List Bool) (hv : v ∈ T.nodes) :
    (psi T C).part v = fib T C v :=
  (psi T C).part_eq_of_mem (Finset.mem_image_of_mem _ hv) (by simp [fib, hv])

theorem psi_dec (T : FBT) (C : Finset (List Bool)) : IsDecomposition (psi T C) := by
  intro B hB
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hB
  refine ⟨top C x, ?_, ?_, ?_, ?_⟩
  · simp only [fib, Finset.mem_filter]
    exact ⟨top_mem T C x hx, top_top C x⟩
  · intro v hv
    simp only [fib, Finset.mem_filter] at hv
    rw [← hv.2]
    exact top_prefix C v
  · intro v hv hne
    simp only [fib, Finset.mem_filter] at hv ⊢
    rw [← hv.2] at hne
    obtain ⟨h0, h1⟩ := ne_nil_of_ne_top C v hne
    refine ⟨dropLast_mem T v hv.1, ?_⟩
    rw [← hv.2, top_of_notMem C v h0 h1]
  · intro v hv
    simp only [fib, Finset.mem_filter] at hv ⊢
    rw [child_iff T v, top_child, top_child]
    split_ifs with hC
    · have h1 := top_ne_child C v false
      have h2 := top_ne_child C v true
      rw [hv.2] at h1 h2
      simp [h1, h2]
    · rw [hv.2]

def phi (T : FBT) (P : Finpartition T.nodes) : Finset (List Bool) :=
  (inner T).filter (fun v => v ++ [false] ∉ P.part v)

theorem phi_psi (T : FBT) (C : Finset (List Bool)) (hC : C ⊆ inner T) :
    phi T (psi T C) = C := by
  ext v
  simp only [phi, Finset.mem_filter]
  constructor
  · rintro ⟨hv, hn⟩
    have hvn : v ∈ T.nodes := (Finset.mem_filter.mp hv).1
    have hc : v ++ [false] ∈ T.nodes := (Finset.mem_filter.mp hv).2
    rw [psi_part T C v hvn] at hn
    simp only [fib, Finset.mem_filter, not_and] at hn
    have := hn hc
    rw [top_child] at this
    by_contra hvC
    simp [hvC] at this
  · intro hvC
    have hv := hC hvC
    have hvn : v ∈ T.nodes := (Finset.mem_filter.mp hv).1
    refine ⟨hv, ?_⟩
    rw [psi_part T C v hvn]
    simp only [fib, Finset.mem_filter, not_and]
    intro _
    rw [top_child]
    simp only [hvC, if_true]
    exact top_ne_child C v false

theorem nil_or_snoc (v : List Bool) : v = [] ∨ ∃ p b, v = p ++ [b] := by
  rcases v.eq_nil_or_concat with h | ⟨L, b, h⟩
  · exact Or.inl h
  · exact Or.inr ⟨L, b, by simpa using h⟩

section dec
variable (T : FBT) (P : Finpartition T.nodes) (hP : IsDecomposition P)
include hP

theorem B1 (p : List Bool) (b : Bool) (hw : p ++ [b] ∈ T.nodes) (h1 : p ∉ phi T P) :
    P.part (p ++ [b]) = P.part p := by
  have hp : p ∈ T.nodes := by simpa using dropLast_mem T _ hw
  have hcf : p ++ [false] ∈ T.nodes ∧ p ++ [true] ∈ T.nodes := by
    rcases b with _ | _
    · exact ⟨hw, (child_iff T _).mp hw⟩
    · exact ⟨(child_iff T _).mpr hw, hw⟩
  have hin : p ∈ inner T := Finset.mem_filter.mpr ⟨hp, hcf.1⟩
  have hf : p ++ [false] ∈ P.part p := by
    by_contra hc
    exact h1 (Finset.mem_filter.mpr ⟨hin, hc⟩)
  have hB : P.part p ∈ P.parts := P.part_mem.mpr hp
  obtain ⟨t, _, _, _, hboth⟩ := hP _ hB
  have hb : p ++ [b] ∈ P.part p := by
    rcases b with _ | _
    · exact hf
    · exact (hboth p (P.mem_part_self.mpr hp)).mp hf
  exact P.part_eq_of_mem hB hb

theorem B1' (p : List Bool) (b : Bool) (hw : p ++ [b] ∈ T.nodes) (h1 : p ∈ phi T P) :
    p ++ [b] ∉ P.part p := by
  have hp : p ∈ T.nodes := by simpa using dropLast_mem T _ hw
  have hn : p ++ [false] ∉ P.part p := (Finset.mem_filter.mp h1).2
  have hB : P.part p ∈ P.parts := P.part_mem.mpr hp
  obtain ⟨t, _, _, _, hboth⟩ := hP _ hB
  intro hb
  rcases b with _ | _
  · exact hn hb
  · exact hn ((hboth p (P.mem_part_self.mpr hp)).mpr hb)

theorem B2 : ∀ n, ∀ v : List Bool, v.length = n → v ∈ T.nodes →
    P.part v = P.part (top (phi T P) v) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro v hl hv
    rcases nil_or_snoc v with rfl | ⟨p, b, rfl⟩
    · rw [top_nil]
    by_cases hc : p ∈ phi T P
    · rw [top_of_mem _ _ (by simp) (by simpa using hc)]
    · rw [top_of_notMem _ _ (by simp) (by simpa using hc), B1 T P hP p b hv hc]
      simp only [List.dropLast_concat]
      exact ih p.length (by simp at hl; omega) p rfl (by simpa using dropLast_mem T _ hv)

theorem B3 (B : Finset (List Bool)) (hB : B ∈ P.parts) (s : List Bool)
    (hpre : ∀ u ∈ B, s <+: u) (hpar : ∀ u ∈ B, u ≠ s → u.dropLast ∈ B)
    (t : List Bool) (ht : t ∈ B) (hst : t = [] ∨ t.dropLast ∈ phi T P) : t = s := by
  by_contra hne
  have hd := hpar t ht hne
  rcases nil_or_snoc t with rfl | ⟨p, b, rfl⟩
  · exact hne (List.prefix_nil.mp (hpre [] ht)).symm
  · simp only [List.dropLast_concat] at hd hst
    have hc : p ∈ phi T P := by simpa using hst
    have htn : p ++ [b] ∈ T.nodes := P.le hB ht
    apply B1' T P hP p b htn hc
    rw [P.part_eq_of_mem hB hd]
    exact ht

theorem part_eq_fib (v : List Bool) (hv : v ∈ T.nodes) : P.part v = fib T (phi T P) v := by
  ext w
  simp only [fib, Finset.mem_filter]
  constructor
  · intro hw
    have hwn : w ∈ T.nodes := P.part_subset v hw
    refine ⟨hwn, ?_⟩
    have hB : P.part v ∈ P.parts := P.part_mem.mpr hv
    have hpw : P.part w = P.part v := P.part_eq_of_mem hB hw
    obtain ⟨s, _, hpre, hpar, _⟩ := hP _ hB
    have h1 : top (phi T P) w ∈ P.part v := by
      rw [← hpw, B2 T P hP _ w rfl hwn]
      exact P.mem_part_self.mpr (top_mem T _ w hwn)
    have h2 : top (phi T P) v ∈ P.part v := by
      rw [B2 T P hP _ v rfl hv]
      exact P.mem_part_self.mpr (top_mem T _ v hv)
    rw [B3 T P hP _ hB s hpre hpar _ h1 (top_start _ w),
      B3 T P hP _ hB s hpre hpar _ h2 (top_start _ v)]
  · rintro ⟨hwn, htop⟩
    have : P.part w = P.part v := by
      rw [B2 T P hP _ w rfl hwn, B2 T P hP _ v rfl hv, htop]
    rw [← this]
    exact P.mem_part_self.mpr hwn

theorem psi_phi : P = psi T (phi T P) := by
  ext B
  change B ∈ P.parts ↔ B ∈ T.nodes.image (fib T (phi T P))
  rw [Finset.mem_image]
  constructor
  · intro hB
    obtain ⟨v, hv⟩ := P.nonempty_of_mem_parts hB
    refine ⟨v, P.le hB hv, ?_⟩
    rw [← part_eq_fib T P hP v (P.le hB hv), P.part_eq_of_mem hB hv]
  · rintro ⟨v, hv, rfl⟩
    rw [← part_eq_fib T P hP v hv]
    exact P.part_mem.mpr hv

omit hP in
theorem phi_empty (hc : P.parts.card < 2) : phi T P = ∅ := by
  by_contra hne
  obtain ⟨v, hv⟩ := Finset.nonempty_iff_ne_empty.mpr hne
  have hin := (Finset.mem_filter.mp hv).1
  have hn := (Finset.mem_filter.mp hv).2
  have hvn : v ∈ T.nodes := (Finset.mem_filter.mp hin).1
  have hcn : v ++ [false] ∈ T.nodes := (Finset.mem_filter.mp hin).2
  have : 1 < P.parts.card := by
    rw [Finset.one_lt_card]
    refine ⟨P.part v, P.part_mem.mpr hvn, P.part (v ++ [false]), P.part_mem.mpr hcn, ?_⟩
    intro he
    apply hn
    rw [he]
    exact P.mem_part_self.mpr hcn
  omega

end dec

theorem top_empty (v : List Bool) : top ∅ v = [] := by
  rcases top_start ∅ v with h | h
  · exact h
  · simp at h

theorem psi_empty_card (T : FBT) : (psi T ∅).parts.card = 1 := by
  change (T.nodes.image (fib T ∅)).card = 1
  have : fib T ∅ = fun _ => T.nodes := by
    funext v
    ext w
    simp [fib, top_empty]
  rw [this]
  rw [Finset.image_const ⟨[], nil_mem T⟩, Finset.card_singleton]

theorem card_dec (T : FBT) :
    Fintype.card {P : Finpartition T.nodes // IsDecomposition P} = 2 ^ T.internal := by
  rw [← card_inner T, ← Finset.card_powerset, ← Fintype.card_coe]
  apply Fintype.card_congr
  exact {
    toFun := fun P => ⟨phi T P.1, Finset.mem_powerset.mpr (Finset.filter_subset _ _)⟩
    invFun := fun C => ⟨psi T C.1, psi_dec T C.1⟩
    left_inv := fun P => Subtype.ext (psi_phi T P.1 P.2).symm
    right_inv := fun C => Subtype.ext (phi_psi T C.1 (Finset.mem_powerset.mp C.2)) }

theorem card_split (T : FBT) :
    Fintype.card {P : Finpartition T.nodes // IsDecomposition P} =
      Fintype.card {P : Finpartition T.nodes // IsDecomposition P ∧ 2 ≤ P.parts.card} + 1 := by
  rw [← Fintype.card_option]
  apply Fintype.card_congr
  exact {
    toFun := fun P => if h : 2 ≤ P.1.parts.card then some ⟨P.1, P.2, h⟩ else none
    invFun := fun o => match o with
      | none => ⟨psi T ∅, psi_dec T ∅⟩
      | some Q => ⟨Q.1, Q.2.1⟩
    left_inv := by
      intro P
      by_cases h : 2 ≤ P.1.parts.card
      · simp [h]
      · simp only [h, dite_false]
        apply Subtype.ext
        have h1 := psi_phi T P.1 P.2
        rw [phi_empty T P.1 (by omega)] at h1
        exact h1.symm
    right_inv := by
      intro o
      rcases o with _ | Q
      · simp [psi_empty_card]
      · simp [Q.2.2] }

end OMA.P447093

open OMA.P447093 in
theorem OMA.solution : type_of% @OMA.S_mo_447093.main := by
  intro T
  have h1 := card_dec T
  have h2 := card_split T
  refine ⟨?_, h1⟩
  omega
