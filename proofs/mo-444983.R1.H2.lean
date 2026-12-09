import OMAReductions.R_mo_444983_R1
import Mathlib

namespace SurgeMO444983
open Finset Function
noncomputable section

abbrev Chain (D : YoungDiagram) (k : ℕ) :=
  {c : Fin (k+1) → YoungDiagram | c 0=D ∧ ∀ i : Fin k,
      c i.succ ≤ c i.castSucc ∧ (c i.castSucc).cells.card=(c i.succ).cells.card+1}

def g (D : YoungDiagram) (k : ℕ) : ℕ := Nat.card (Chain D k)

lemma chain_anti {D k} (c : Chain D k) : Antitone c.val :=
  Fin.antitone_iff_succ_le.mpr fun i => (c.property.2 i).1

lemma chain_top {D k} (c : Chain D k) (i : Fin (k+1)) : c.val i ≤ D := by
  exact (chain_anti c (Fin.zero_le i)).trans_eq c.property.1

lemma chain_card {D k} (c : Chain D k) (i : Fin (k+1)) :
    (c.val i).cells.card+i.val=D.cells.card := by
  induction i using Fin.induction with
  | zero => simp [c.property.1]
  | succ i ih =>
    change (c.val i.succ).cells.card + (i.val+1) = _
    change (c.val i.castSucc).cells.card + i.val = _ at ih
    have he := (c.property.2 i).2
    omega

lemma drop_exists {D k} (c : Chain D k) (i : Fin k) :
    ∃ x, (c.val i.castSucc).cells \ (c.val i.succ).cells = {x} := by
  apply Finset.card_eq_one.mp
  rw [Finset.card_sdiff_of_subset (YoungDiagram.cells_subset_iff.mpr (c.property.2 i).1),
    (c.property.2 i).2]
  omega

noncomputable def drop {D k} (c : Chain D k) (i : Fin k) := (drop_exists c i).choose

lemma drop_mem {D k} (c : Chain D k) (i : Fin k) :
    drop c i ∈ (c.val i.castSucc).cells ∧ drop c i ∉ (c.val i.succ).cells := by
  apply Finset.mem_sdiff.mp
  rw [show (c.val i.castSucc).cells \ (c.val i.succ).cells = {drop c i}
    from (drop_exists c i).choose_spec]
  exact mem_singleton_self _

lemma next_cells {D k} (c : Chain D k) (i : Fin k) :
    (c.val i.succ).cells = (c.val i.castSucc).cells.erase (drop c i) := by
  ext x
  have sub := YoungDiagram.cells_subset_iff.mpr (c.property.2 i).1
  have de := drop_mem c i
  simp only [mem_erase]
  constructor
  · intro hx
    exact ⟨fun h => de.2 (h ▸ hx),sub hx⟩
  · rintro ⟨hne,hx⟩
    by_contra hn
    have hb := Finset.mem_sdiff.mpr ⟨hx,hn⟩
    rw [show (c.val i.castSucc).cells \ (c.val i.succ).cells = {drop c i}
      from (drop_exists c i).choose_spec] at hb
    exact hne (mem_singleton.mp hb)

lemma drop_inj {D k} (c : Chain D k) : Injective (drop c) := by
  have aux (i j : Fin k) (h : i < j) : drop c i ≠ drop c j := by
    have h' : i.succ ≤ j.castSucc := by
      change i.val + 1 ≤ j.val
      exact h
    intro eq
    apply (drop_mem c i).2
    rw [eq]
    exact (YoungDiagram.cells_subset_iff.mpr (chain_anti c h')) (drop_mem c j).1
  intro i j h
  exact lt_trichotomy i j |>.elim (fun hlt => False.elim (aux i j hlt h)) fun hg =>
    hg.elim id fun hlt => False.elim (aux j i hlt h.symm)

noncomputable def trace {D k} (c : Chain D k) : Fin k ↪ ↥D.cells where
  toFun i := ⟨drop c i, (YoungDiagram.cells_subset_iff.mpr (chain_top c i.castSucc)) (drop_mem c i).1⟩
  inj' _ _ eq := drop_inj c (congrArg Subtype.val eq)

lemma trace_inj {D k} : Injective (@trace D k) := by
  intro c d h
  apply Subtype.ext
  funext i
  induction i using Fin.induction with
  | zero => exact c.property.1.trans d.property.1.symm
  | succ i ih =>
    apply YoungDiagram.ext
    have e : drop c i = drop d i := congrArg (fun f : Fin k ↪ ↥D.cells => (f i).val) h
    rw [next_cells, next_cells, ih, e]

instance {D k} : Finite (Chain D k) := Finite.of_injective _ trace_inj

lemma g_le (D : YoungDiagram) (k : ℕ) : g D k ≤ D.cells.card.factorial := by
  classical
  calc g D k ≤ Nat.card (Fin k ↪ ↥D.cells) := Nat.card_le_card_of_injective _ trace_inj
    _ = D.cells.card.descFactorial k := by
      rw [Nat.card_eq_fintype_card, Fintype.card_embedding_eq]
      simp
    _ ≤ _ := by
      by_cases h : k ≤ D.cells.card
      · rw [Nat.descFactorial_eq_div h]; exact Nat.div_le_self _ _
      · rw [Nat.descFactorial_of_lt (by omega)]; exact Nat.zero_le _

end
end SurgeMO444983
namespace SurgeMO444983
open Finset Function
noncomputable section

def rect (a b : ℕ) : YoungDiagram where
  cells := range a ×ˢ range b
  isLowerSet := by
    intro p q hpq hq
    have H := Finset.mem_product.mp hq
    exact Finset.mem_product.mpr ⟨mem_range.mpr (hpq.1.trans_lt (mem_range.mp H.1)),
      mem_range.mpr (hpq.2.trans_lt (mem_range.mp H.2))⟩

@[simp] lemma mem_rect {x : ℕ × ℕ} {a b} : x ∈ rect a b ↔ x.1<a ∧ x.2<b := by
  change x ∈ range a ×ˢ range b ↔ _
  simp

@[simp] lemma card_rect (a b : ℕ) : (rect a b).cells.card = a*b := by
  change (range a ×ˢ range b).card = _
  simp

lemma transpose_rect (a b : ℕ) : (rect a b).transpose = rect b a := by
  apply SetLike.ext
  intro x
  rw [YoungDiagram.mem_transpose,mem_rect,mem_rect]
  exact and_comm

def IsCorner (D : YoungDiagram) (x : ℕ × ℕ) : Prop :=
  x ∈ D ∧ ∀ y ∈ D, x ≤ y → y = x

lemma corner_above {D : YoungDiagram} {x : ℕ × ℕ} (hx : x ∈ D) :
    ∃ r, x ≤ r ∧ IsCorner D r := by
  classical
  let S := D.cells.filter (fun y => x ≤ y)
  have hs : S.Nonempty := ⟨x,mem_filter.mpr ⟨hx,le_rfl⟩⟩
  obtain ⟨r, hr, hm⟩ := Finset.exists_max_image S (fun y => y.1+y.2) hs
  have h := mem_filter.mp hr
  refine ⟨r,h.2,h.1,?_⟩
  intro y hy hry
  have e := hm y (mem_filter.mpr ⟨hy,h.2.trans hry⟩)
  apply Prod.ext
  · have h₁ := hry.1; have h₂ := hry.2; omega
  · have h₁ := hry.1; have h₂ := hry.2; omega

noncomputable def eraseCorner {D x} (hx : IsCorner D x) : YoungDiagram := by
  refine ⟨D.cells.erase x,?_⟩
  intro b a hab hb
  change b ∈ D.cells.erase x at hb
  change a ∈ D.cells.erase x
  obtain ⟨hne,hb'⟩ := mem_erase.mp hb
  refine mem_erase.mpr ⟨?_,D.isLowerSet hab hb'⟩
  rintro rfl
  exact hne (hx.2 b hb' hab)

def cornerChain {D x} (hx : IsCorner D x) : Chain D 1 := by
  let f : Fin 2 → YoungDiagram := Fin.cases D (fun _ => eraseCorner hx)
  refine ⟨f,rfl,?_⟩
  intro i
  have : i = 0 := Subsingleton.elim _ _
  subst i
  change eraseCorner hx ≤ D ∧ D.cells.card = (D.cells.erase x).card+1
  refine ⟨YoungDiagram.cells_subset_iff.mp (erase_subset _ _),?_⟩
  rw [card_erase_of_mem hx.1]
  have h := card_pos.mpr (show D.cells.Nonempty from ⟨x,hx.1⟩)
  omega

lemma corner_unique {D : YoungDiagram} (h : g D 1 ≤ 1) {x y} (hx : IsCorner D x)
    (hy : IsCorner D y) : x = y := by
  have h' : (Chain D 1).ncard ≤ 1 := by rwa [← Nat.card_coe_set_eq]
  have eq := (Set.ncard_le_one (hs := Set.toFinite (Chain D 1))).mp h' (cornerChain hx).val (cornerChain hx).property
    (cornerChain hy).val (cornerChain hy).property
  have er : D.cells.erase x = D.cells.erase y :=
    congrArg (fun (f : Fin 2 → YoungDiagram) => (f 1).cells) eq
  by_contra hn
  have mem : x ∈ D.cells.erase y := mem_erase.mpr ⟨hn,hx.1⟩
  rw [← er] at mem
  exact (mem_erase.mp mem).1 rfl

lemma is_rect (D : YoungDiagram) (h : g D 1 ≤ 1) : ∃ a b, D = rect a b := by
  by_cases hn : D.cells.Nonempty
  · obtain ⟨x,hx⟩ := hn
    obtain ⟨r,_,hr⟩ := corner_above (show x ∈ D from hx)
    refine ⟨r.1+1,r.2+1,?_⟩
    apply SetLike.ext
    intro p
    rw [mem_rect]
    constructor
    · intro hp
      obtain ⟨q,hq,hmax⟩ := corner_above hp
      rw [corner_unique h hmax hr] at hq
      exact ⟨Nat.lt_succ_of_le hq.1,Nat.lt_succ_of_le hq.2⟩
    · rintro ⟨h₁,h₂⟩
      exact D.isLowerSet ⟨Nat.le_of_lt_succ h₁,Nat.le_of_lt_succ h₂⟩ hr.1
  · refine ⟨0,0,YoungDiagram.ext ?_⟩
    have he := Finset.not_nonempty_iff_eq_empty.mp hn
    simpa [rect] using he

end
end SurgeMO444983
namespace SurgeMO444983
open Finset Function
noncomputable section

def rot (a b : ℕ) (p : ℕ × ℕ) : ℕ × ℕ := (a-1-p.1,b-1-p.2)

lemma rot_mem {a b p} (hp : p ∈ rect a b) : rot a b p ∈ rect a b := by
  rw [mem_rect] at hp ⊢
  rcases hp with ⟨hp,hq⟩
  change a-1-p.1 < a ∧ b-1-p.2 < b
  omega

lemma rot_rot {a b p} (hp : p ∈ rect a b) : rot a b (rot a b p) = p := by
  rw [mem_rect] at hp
  rcases hp with ⟨hp,hq⟩
  apply Prod.ext <;> dsimp [rot] <;> omega

lemma rot_anti {a b : ℕ} {p q : ℕ × ℕ} (h : p ≤ q) : rot a b q ≤ rot a b p :=
  ⟨Nat.sub_le_sub_left h.1 _,Nat.sub_le_sub_left h.2 _⟩

noncomputable def flip (a b : ℕ) (D : YoungDiagram) : YoungDiagram := by
  classical
  refine ⟨(rect a b).cells.filter (fun p => rot a b p ∉ D),?_⟩
  intro q p hpq hq
  change q ∈ (rect a b).cells.filter _ at hq
  change p ∈ (rect a b).cells.filter _
  obtain ⟨hr,hn⟩ := mem_filter.mp hq
  exact mem_filter.mpr ⟨(rect a b).isLowerSet hpq hr,
    fun hh => hn (D.isLowerSet (rot_anti hpq) hh)⟩

@[simp] lemma mem_flip {a b D p} : p ∈ flip a b D ↔ p ∈ rect a b ∧ rot a b p ∉ D := by
  classical
  exact mem_filter

lemma flip_top (a b : ℕ) (D : YoungDiagram) : flip a b D ≤ rect a b :=
  fun _ h => (mem_flip.mp h).1

lemma flip_anti (a b : ℕ) : Antitone (flip a b) :=
  fun _ _ h _ hp => mem_flip.mpr ⟨(mem_flip.mp hp).1,fun hn => (mem_flip.mp hp).2 (h hn)⟩

lemma flip_flip {a b D} (h : D ≤ rect a b) : flip a b (flip a b D) = D := by
  classical
  apply SetLike.ext
  intro p
  by_cases hp : p ∈ rect a b
  · simp [hp,rot_mem hp,rot_rot hp]
  · simp [hp,show p ∉ D from fun h' => hp (h h')]

lemma flip_full (a b : ℕ) : flip a b (rect a b) = ⊥ := by
  apply SetLike.ext
  intro p
  simp only [mem_flip,YoungDiagram.notMem_bot,iff_false]
  exact fun h => h.2 (rot_mem h.1)

lemma flip_empty (a b : ℕ) : flip a b ⊥ = rect a b := by
  rw [← flip_full a b,flip_flip le_rfl]

lemma card_flip {a b D} (h : D ≤ rect a b) :
    (flip a b D).cells.card + D.cells.card = (rect a b).cells.card := by
  classical
  let S := (rect a b).cells \ D.cells
  have he : (flip a b D).cells = S.image (rot a b) := by
    ext p
    change p ∈ flip a b D ↔ p ∈ S.image (rot a b)
    rw [mem_flip,mem_image]
    constructor
    · rintro ⟨hp,hn⟩
      exact ⟨rot a b p, mem_sdiff.mpr ⟨rot_mem hp,hn⟩,rot_rot hp⟩
    · rintro ⟨q,hq,rfl⟩
      have h' := mem_sdiff.mp hq
      refine ⟨rot_mem h'.1,?_⟩
      rw [rot_rot h'.1]
      exact h'.2
  have inj : Set.InjOn (rot a b) (S : Set (ℕ × ℕ)) := by
    intro p hp q hq eq
    have hp' : p ∈ rect a b := (mem_sdiff.mp hp).1
    have hq' : q ∈ rect a b := (mem_sdiff.mp hq).1
    exact (rot_rot hp').symm.trans ((congrArg (rot a b) eq).trans (rot_rot hq'))
  rw [he,card_image_of_injOn inj]
  exact card_sdiff_add_card_eq_card (YoungDiagram.cells_subset_iff.mpr h)

end
end SurgeMO444983
namespace SurgeMO444983
open Finset Function
noncomputable section

abbrev Growth (a b k : ℕ) :=
  {c : Fin (k+1) → YoungDiagram | c 0=⊥ ∧ (∀ i, c i ≤ rect a b) ∧ ∀ i : Fin k,
      c i.castSucc ≤ c i.succ ∧ (c i.succ).cells.card=(c i.castSucc).cells.card+1}

lemma growth_card {a b k} (c : Growth a b k) (i : Fin (k+1)) : (c.val i).cells.card = i.val := by
  induction i using Fin.induction with
  | zero => simp [c.property.1]
  | succ i ih =>
    change (c.val i.succ).cells.card = i.val+1
    rw [(c.property.2.2 i).2,ih]
    rfl

def toGrowth {a b k} (c : Chain (rect a b) k) : Growth a b k := by
  refine ⟨fun i => flip a b (c.val i), ?_, fun i => flip_top _ _ _,?_⟩
  · change flip a b (c.val 0) = ⊥
    rw [c.property.1,flip_full]
  · intro i
    refine ⟨flip_anti _ _ (c.property.2 i).1,?_⟩
    change (flip a b (c.val i.succ)).cells.card =
      (flip a b (c.val i.castSucc)).cells.card+1
    have h₀ := card_flip (chain_top c i.castSucc)
    have h₁ := card_flip (chain_top c i.succ)
    have h₂ := (c.property.2 i).2
    omega

def toChain {a b k} (c : Growth a b k) : Chain (rect a b) k := by
  refine ⟨fun i => flip a b (c.val i), ?_, ?_⟩
  · change flip a b (c.val 0) = rect a b
    rw [c.property.1,flip_empty]
  · intro i
    refine ⟨flip_anti _ _ (c.property.2.2 i).1,?_⟩
    change (flip a b (c.val i.castSucc)).cells.card =
      (flip a b (c.val i.succ)).cells.card+1
    have h₀ := card_flip (c.property.2.1 i.castSucc)
    have h₁ := card_flip (c.property.2.1 i.succ)
    have h₂ := (c.property.2.2 i).2
    omega

def growthEquiv (a b k : ℕ) : Chain (rect a b) k ≃ Growth a b k where
  toFun := toGrowth
  invFun := toChain
  left_inv c := Subtype.ext (funext fun i => flip_flip (chain_top c i))
  right_inv c := Subtype.ext (funext fun i => flip_flip (c.property.2.1 i))

instance {a b k} : Finite (Growth a b k) := Finite.of_injective _ (growthEquiv a b k).symm.injective

lemma coord_lt_card {D : YoungDiagram} {p : ℕ × ℕ} (h : p ∈ D) :
    p.1 < D.cells.card ∧ p.2 < D.cells.card := by
  obtain ⟨x,y⟩ := p
  have hy : (x,0) ∈ D := D.up_left_mem le_rfl (Nat.zero_le y) h
  have hx : (0,y) ∈ D := D.up_left_mem (Nat.zero_le x) le_rfl h
  have hc : x < D.colLen 0 := YoungDiagram.mem_iff_lt_colLen.mp hy
  have hr : y < D.rowLen 0 := YoungDiagram.mem_iff_lt_rowLen.mp hx
  rw [D.colLen_eq_card] at hc
  rw [D.rowLen_eq_card] at hr
  exact ⟨hc.trans_le (Finset.card_le_card fun q hq => (YoungDiagram.mem_col_iff.mp hq).1),
    hr.trans_le (Finset.card_le_card fun q hq => (YoungDiagram.mem_row_iff.mp hq).1)⟩

def growCast {a b c d k} (hc : k ≤ c) (hd : k ≤ d) (u : Growth a b k) : Growth c d k := by
  refine ⟨u.val,u.property.1,?_,u.property.2.2⟩
  intro i p hp
  rw [mem_rect]
  obtain ⟨l,r⟩ := coord_lt_card hp
  rw [growth_card u i] at l r
  have hi : i.val ≤ k := by have hi := i.isLt; omega
  exact ⟨l.trans_le (hi.trans hc),r.trans_le (hi.trans hd)⟩

lemma growCast_inj {a b c d k} (hc : k ≤ c) (hd : k ≤ d) :
    Injective (@growCast a b c d k hc hd) :=
  fun _ _ h => Subtype.ext (congrArg (fun u : Growth c d k => u.val) h)

lemma rect_le {a b c d : ℕ} (h : a ≤ c) (i : b ≤ d) : rect a b ≤ rect c d := by
  intro p hp
  obtain ⟨hp,hq⟩ := mem_rect.mp hp
  exact mem_rect.mpr ⟨hp.trans_le h,hq.trans_le i⟩

def stripX {a b k : ℕ} (ha : k ≤ a) (hb : 1 ≤ b) : Growth a b k := by
  refine ⟨fun i => rect i.val 1, ?_, ?_, ?_⟩
  · apply YoungDiagram.ext
    simp [rect]
  · intro i
    apply rect_le (by have hi := i.isLt; omega) hb
  · intro i
    refine ⟨rect_le (by change i.val ≤ i.val+1; omega) le_rfl,?_⟩
    simp

def stripY {a b k : ℕ} (ha : 1 ≤ a) (hb : k ≤ b) : Growth a b k := by
  refine ⟨fun i => rect 1 i.val, ?_, ?_, ?_⟩
  · apply YoungDiagram.ext
    simp [rect]
  · intro i
    apply rect_le ha (by have hi := i.isLt; omega)
  · intro i
    refine ⟨rect_le le_rfl (by change i.val ≤ i.val+1; omega),?_⟩
    simp

lemma deficit {a b c d : ℕ} (h : min a b < min c d) :
    g (rect a b) (min a b+1) < g (rect c d) (min a b+1) := by
  let k := min a b+1
  have hc : k ≤ c := (Nat.succ_le_of_lt h).trans (min_le_left _ _)
  have hd : k ≤ d := (Nat.succ_le_of_lt h).trans (min_le_right _ _)
  have hk : 1 ≤ k := by dsimp [k]; omega
  let f : Growth a b k → Growth c d k := growCast hc hd
  have hinj : Injective f := growCast_inj hc hd
  have hns : ¬ Surjective f := by
    intro H
    by_cases hab : a ≤ b
    · obtain ⟨u,hu⟩ := H (stripX hc (hk.trans hd))
      have e : u.val (Fin.last k) = rect k 1 :=
        congrArg (fun q : Growth c d k => q.val (Fin.last k)) hu
      have m : (a,0) ∈ u.val (Fin.last k) := by
        rw [e,mem_rect]
        simp [k,min_eq_left hab]
      have hm := mem_rect.mp (u.property.2.1 (Fin.last k) m)
      omega
    · obtain ⟨u,hu⟩ := H (stripY (hk.trans hc) hd)
      have e : u.val (Fin.last k) = rect 1 k :=
        congrArg (fun q : Growth c d k => q.val (Fin.last k)) hu
      have m : (0,b) ∈ u.val (Fin.last k) := by
        rw [e,mem_rect]
        simp [k,min_eq_right (by omega : b≤a)]
      have hm := mem_rect.mp (u.property.2.1 (Fin.last k) m)
      omega
  change Nat.card (Chain (rect a b) k) < Nat.card (Chain (rect c d) k)
  rw [Nat.card_congr (growthEquiv a b k),Nat.card_congr (growthEquiv c d k)]
  exact lt_of_not_ge (fun hge => hns (hinj.bijective_of_nat_card_le hge).2)

end
end SurgeMO444983
namespace SurgeMO444983
open Finset Function
noncomputable section

lemma eq_profile {D E : YoungDiagram} {n : ℕ} (hD : D.cells.card = n) (hE : E.cells.card = n)
    (he : Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (g D)) =
      Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (g E))) :
    ∀ k ≤ n, g D k = g E k := by
  have hd (X : YoungDiagram) (hX : X.cells.card = n) :
      (List.range (n+1)).map (g X) ∈
        {L : List ℕ | L.length = n+1 ∧ ∀ x ∈ L, x < n.factorial+2} := by
    change ((List.range (n+1)).map (g X)).length = n+1 ∧ _
    refine ⟨by simp,?_⟩
    intro x hx
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp hx
    have hb := g_le X k
    rw [hX] at hb
    omega
  have hl := (Nat.injOn_ofDigits (by omega : 1 < n.factorial+2) (n+1)) (hd D hD) (hd E hE) he
  intro k hk
  exact List.map_inj_left.mp hl k (List.mem_range.mpr (by omega))

lemma step_le_area {a b k : ℕ} (h₁ : k ≤ a) (h₂ : k ≤ b) (h₃ : 1 ≤ k) : k ≤ a*b := by
  simpa only [Nat.mul_one] using Nat.mul_le_mul h₁ (h₃.trans h₂)

lemma min_mul_max (a b : ℕ) : min a b * max a b = a*b := by
  rcases le_total a b with h|h
  · simp [min_eq_left h,max_eq_right h]
  · simp [min_eq_right h,max_eq_left h,Nat.mul_comm]

lemma unique_rect {a b c d n : ℕ} (hD : (rect a b).cells.card = n)
    (hE : (rect c d).cells.card = n)
    (prof : ∀ k ≤ n, g (rect a b) k = g (rect c d) k) :
    rect c d = rect a b ∨ rect c d = (rect a b).transpose := by
  by_cases hn : n=0
  · left
    apply YoungDiagram.ext
    exact (Finset.card_eq_zero.mp (hE.trans hn)).trans (Finset.card_eq_zero.mp (hD.trans hn)).symm
  have prod : a*b = c*d := (card_rect a b).symm.trans (hD.trans (hE.symm.trans (card_rect c d)))
  have em : min a b = min c d := by
    apply le_antisymm
    · by_contra! h
      have hc : min c d+1 ≤ a := (Nat.succ_le_of_lt h).trans (min_le_left _ _)
      have hd : min c d+1 ≤ b := (Nat.succ_le_of_lt h).trans (min_le_right _ _)
      have hk := (step_le_area hc hd (by omega)).trans ((card_rect a b).symm.trans hD).le
      have hp := prof _ hk
      have hh := deficit h
      omega
    · by_contra! h
      have hc : min a b+1 ≤ c := (Nat.succ_le_of_lt h).trans (min_le_left _ _)
      have hd : min a b+1 ≤ d := (Nat.succ_le_of_lt h).trans (min_le_right _ _)
      have hk := (step_le_area hc hd (by omega)).trans ((card_rect c d).symm.trans hE).le
      have hp := prof _ hk
      have hh := deficit h
      omega
  have hab : 0 < min a b := by
    by_contra! he
    have hx : min a b = 0 := by omega
    have hzero := min_mul_max a b
    rw [hx,zero_mul,← card_rect a b,hD] at hzero
    exact hn hzero.symm
  have ex : max a b = max c d := by
    apply Nat.eq_of_mul_eq_mul_left hab
    calc min a b * max a b = a*b := min_mul_max a b
      _ = c*d := prod
      _ = min c d * max c d := (min_mul_max c d).symm
      _ = min a b * max c d := by rw [em]
  rw [transpose_rect]
  rcases le_total a b with h|h <;> rcases le_total c d with j|j
  · simp only [min_eq_left h,min_eq_left j] at em
    simp only [max_eq_right h,max_eq_right j] at ex
    exact Or.inl (by rw [em,ex])
  · simp only [min_eq_left h,min_eq_right j] at em
    simp only [max_eq_right h,max_eq_left j] at ex
    exact Or.inr (by rw [em,ex])
  · simp only [min_eq_right h,min_eq_left j] at em
    simp only [max_eq_left h,max_eq_right j] at ex
    exact Or.inr (by rw [em,ex])
  · simp only [min_eq_right h,min_eq_right j] at em
    simp only [max_eq_left h,max_eq_left j] at ex
    exact Or.inl (by rw [em,ex])

theorem separation : ∀ n (D E : YoungDiagram), D.cells.card=n → E.cells.card=n →
    g D 1 ≤ 1 → g E 1 ≤ 1 →
    Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (g D)) =
      Nat.ofDigits (n.factorial+2) ((List.range (n+1)).map (g E)) → E=D ∨ E=D.transpose := by
  intro n D E hD hE h₁ h₂ eq
  have prof := eq_profile hD hE eq
  obtain ⟨a,b,rfl⟩ := is_rect D h₁
  obtain ⟨c,d,rfl⟩ := is_rect E h₂
  exact unique_rect hD hE prof

end
end SurgeMO444983

theorem OMA.solution : OMA.R_mo_444983_R1.H2 :=
  SurgeMO444983.separation
