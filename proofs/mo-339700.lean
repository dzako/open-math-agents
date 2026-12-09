import OMAStatements.S_mo_339700

-- Adapted from the Apache-2.0 open batch PR #187088 by xor2k.

/-!
For each set of cycle sizes, take finite disjoint unions of induced subposets of
even cycles, oriented from even to odd vertices. A full cycle is allowed exactly
when its size is selected. Successive stages retain the old blocks and attach
fresh blocks that project to single vertices. The pullbacks of the finite
lower-set lattices form a countable lattice.

A nontrivial interval is the limit of the system restricted to the difference
of its endpoints. This restricted system still admits every finite family of
allowed block attachments, so alternating factorizations give the required
order isomorphism. The selected cycles are detected by the two-valued bounded
lattice homomorphisms.
-/

namespace OMA.IntervalLattices

open Set
open scoped Classical
noncomputable section

/-- Vertices of disjoint bipartitely oriented even cycles. -/
structure Vertex where
  label : ℕ
  code : ℕ
  index : ℕ
deriving DecidableEq, Encodable

theorem Vertex.ext {x y : Vertex} (hl : x.label = y.label) (hc : x.code = y.code)
    (hi : x.index = y.index) : x = y := by
  cases x
  cases y
  congr

def Vertex.key (x : Vertex) : ℕ × ℕ := (x.label, x.code)

def size (n : ℕ) := 2 * (n + 2)

def Adj (n a b : ℕ) : Prop :=
  a + 1 = b ∨ b + 1 = a ∨ (a = 0 ∧ b + 1 = size n) ∨ (b = 0 ∧ a + 1 = size n)

def Edge (n a b : ℕ) : Prop :=
  a % 2 = 0 ∧ b % 2 = 1 ∧ Adj n a b

instance : PartialOrder Vertex where
  le x y := x.key = y.key ∧ (x.index = y.index ∨ Edge x.code x.index y.index)
  le_refl x := ⟨rfl, Or.inl rfl⟩
  le_trans x y z h g := by
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨g₁, g₂⟩ := g
    have hc := congrArg Prod.snd h₁
    change x.code = y.code at hc
    refine ⟨h₁.trans g₁, ?_⟩
    rw [← hc] at g₂
    rcases h₂ with e | e
    · rwa [← e] at g₂
    rcases g₂ with e' | e'
    · simpa only [← e'] using Or.inr e
    · exact False.elim (by have := e.2.1; have := e'.1; omega)
  le_antisymm x y h g := by
    obtain ⟨h₁, h₂⟩ := h
    obtain ⟨_, g₂⟩ := g
    obtain ⟨hl, hc⟩ := Prod.mk.inj h₁
    apply Vertex.ext hl hc
    rcases h₂ with e | e
    · exact e
    rcases g₂ with e' | e'
    · exact e'.symm
    · exact False.elim (by have := e.2.1; have := e'.1; omega)

theorem vertex_le (x y : Vertex) :
    x ≤ y ↔ x.key = y.key ∧ (x.index = y.index ∨ Edge x.code x.index y.index) := Iff.rfl

def block (l n : ℕ) (u : Finset ℕ) : Finset Vertex :=
  u.map ⟨Vertex.mk l n, fun _ _ h => congrArg Vertex.index h⟩

@[simp] theorem mem_block {l n : ℕ} {u : Finset ℕ} {x : Vertex} :
    x ∈ block l n u ↔ x.key = (l, n) ∧ x.index ∈ u := by
  unfold block
  rw [Finset.mem_map]
  constructor
  · rintro ⟨k, hk, rfl⟩
    exact ⟨rfl, hk⟩
  · rintro ⟨he, hx⟩
    exact ⟨x.index, hx, Vertex.ext (congrArg Prod.fst he).symm
      (congrArg Prod.snd he).symm rfl⟩

def indices (P : Finset Vertex) (b : ℕ × ℕ) : Finset ℕ :=
  (P.filter fun x => x.key = b).image Vertex.index

@[simp] theorem mem_indices {P : Finset Vertex} {l n k : ℕ} :
    k ∈ indices P (l, n) ↔ Vertex.mk l n k ∈ P := by
  simp only [indices, Finset.mem_image, Finset.mem_filter]
  constructor
  · rintro ⟨x, ⟨hx, h⟩, hk⟩
    obtain ⟨hl, hn⟩ := Prod.mk.inj h
    have e : x = Vertex.mk l n k := Vertex.ext hl hn hk
    exact e ▸ hx
  · exact fun h => ⟨_, ⟨h, rfl⟩, rfl⟩

def Allowed (s : Set ℕ) (n : ℕ) (u : Finset ℕ) : Prop :=
  u ⊆ Finset.range (size n) ∧ (Finset.range (size n) ⊆ u → n ∈ s)

def Valid (s : Set ℕ) (P : Finset Vertex) : Prop :=
  ∀ l n, Allowed s n (indices P (l, n))

theorem Allowed.mono {s : Set ℕ} {n : ℕ} {u v : Finset ℕ}
    (h : Allowed s n v) (hu : u ⊆ v) : Allowed s n u :=
  ⟨hu.trans h.1, fun h' => h.2 (h'.trans hu)⟩

theorem Valid.mono {s : Set ℕ} {P Q : Finset Vertex} (h : Valid s Q)
    (hPQ : P ⊆ Q) : Valid s P :=
  fun l n => (h l n).mono fun _ hk => mem_indices.mpr (hPQ (mem_indices.mp hk))

theorem allowed_singleton (s : Set ℕ) : Allowed s 0 {0} := by
  constructor
  · simp [size]
  · intro h
    have h' := h (x := 1) (by simp [size])
    simp at h'

abbrev Stage (P : Finset Vertex) := {x : Vertex // x ∈ P}

/-- A split projection retains one exact copy of each block and collapses every other
block to a single vertex. -/
structure Split (P Q : Finset Vertex) where
  up : Stage P → Stage Q
  down : Stage Q → Stage P
  left : Function.LeftInverse down up
  code : ∀ x, (up x).val.code = x.val.code
  index : ∀ x, (up x).val.index = x.val.index
  key : ∀ x y, (up x).val.key = (up y).val.key ↔ x.val.key = y.val.key
  full : ∀ x (y : Stage Q), y.val.key = (up x).val.key → y ∈ Set.range up
  collapse : ∀ x y, x.val.key = y.val.key → x ∉ Set.range up → down x = down y

namespace Split

variable {P Q R : Finset Vertex}

theorem up_le (f : Split P Q) (x y : Stage P) : f.up x ≤ f.up y ↔ x ≤ y := by
  change _ ∧ _ ↔ _ ∧ _
  rw [f.key, f.index, f.index, f.code]

theorem surj (f : Split P Q) : Function.Surjective f.down := f.left.surjective

theorem mono (f : Split P Q) : Monotone f.down := by
  intro x y h
  have hk := (vertex_le x.val y.val |>.mp h).1
  by_cases hx : x ∈ Set.range f.up
  · obtain ⟨a, rfl⟩ := hx
    obtain ⟨b, rfl⟩ := f.full a y hk.symm
    simpa only [f.left a, f.left b] using (f.up_le a b).mp h
  · exact le_of_eq (f.collapse _ _ hk hx)

def refl (P : Finset Vertex) : Split P P where
  up := id
  down := id
  left := fun _ => rfl
  code := fun _ => rfl
  index := fun _ => rfl
  key := fun _ _ => Iff.rfl
  full := fun _ y _ => ⟨y, rfl⟩
  collapse := fun x _ _ h => False.elim (h ⟨x, rfl⟩)

def trans (f : Split P Q) (g : Split Q R) : Split P R where
  up := g.up ∘ f.up
  down := f.down ∘ g.down
  left := fun x => (congrArg f.down (g.left (f.up x))).trans (f.left x)
  code := fun x => (g.code _).trans (f.code x)
  index := fun x => (g.index _).trans (f.index x)
  key := fun x y => (g.key _ _).trans (f.key x y)
  full := by
    intro x y h
    obtain ⟨z, rfl⟩ := g.full (f.up x) y h
    obtain ⟨w, rfl⟩ := f.full x z ((g.key _ _).mp h)
    exact ⟨w, rfl⟩
  collapse := by
    intro x y hk hx
    by_cases h : x ∈ Set.range g.up
    · obtain ⟨a, rfl⟩ := h
      obtain ⟨b, rfl⟩ := g.full a y hk.symm
      simpa only [Function.comp_apply, g.left a, g.left b] using
        f.collapse a b ((g.key _ _).mp hk) (by rintro ⟨c, rfl⟩; exact hx ⟨c, rfl⟩)
    · exact congrArg f.down (g.collapse _ _ hk h)

theorem eq_of_up_down (f g : Split P Q) (hu : f.up = g.up) (hd : f.down = g.down) :
    f = g := by cases f; cases g; cases hu; cases hd; rfl

end Split

structure Tower where
  stage : ℕ → Finset Vertex
  step : ∀ i, Split (stage i) (stage (i+1))
  step_up : ∀ i (x : Stage (stage i)), ((step i).up x).val = x.val

namespace Tower

variable (T : Tower)

def link {i j : ℕ} (h : i ≤ j) : Split (T.stage i) (T.stage j) :=
  Nat.leRec (motive := fun j _ => Split (T.stage i) (T.stage j))
    (Split.refl _) (fun {k} _ f => Split.trans f (T.step k)) h

@[simp] theorem link_refl (i : ℕ) : T.link (le_refl i) = Split.refl _ := Nat.leRec_self _ _

theorem link_succ {i j : ℕ} (h : i ≤ j) :
    T.link (Nat.le.step h) = (T.link h).trans (T.step j) := Nat.leRec_succ _ _ h

theorem link_trans {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) :
    T.link (h.trans g) = (T.link h).trans (T.link g) := by
  induction g with
  | refl => rw [link_refl]; exact Split.eq_of_up_down _ _ rfl rfl
  | step g ih =>
    rw [T.link_succ (h.trans g), T.link_succ g, ih]
    exact Split.eq_of_up_down _ _ rfl rfl

@[simp] theorem link_up {i j : ℕ} (h : i ≤ j) (x : Stage (T.stage i)) :
    ((T.link h).up x).val = x.val := by
  induction h with
  | refl => rw [link_refl]; rfl
  | step h ih => rw [T.link_succ h]; exact (T.step_up _ _).trans ih

theorem stage_mono {i j : ℕ} (h : i ≤ j) : T.stage i ⊆ T.stage j := by
  intro x hx
  have hh := ((T.link h).up ⟨x, hx⟩).property
  rwa [T.link_up] at hh

abbrev down {i j : ℕ} (h : i ≤ j) := (T.link h).down

@[simp] theorem down_refl (i : ℕ) (x : Stage (T.stage i)) : T.down (le_refl i) x = x := by unfold down; rw [link_refl]; rfl

theorem down_comp {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) (x : Stage (T.stage k)) :
    T.down h (T.down g x) = T.down (h.trans g) x := by unfold down; rw [T.link_trans h g]; rfl

theorem down_of_mem {i j : ℕ} (h : i ≤ j) (x : Stage (T.stage j)) (hx : x.val ∈ T.stage i) :
    T.down h x = ⟨x.val, hx⟩ := by
  rw [← (T.link h).left ⟨x.val, hx⟩]
  congr 1
  exact Subtype.ext (T.link_up h ⟨x.val, hx⟩).symm

end Tower

structure Request where
  parent : Vertex
  code : ℕ
  shape : Finset ℕ
  id : ℕ
deriving DecidableEq, Encodable

def fresh (P : Finset Vertex) (r : Request) : ℕ :=
  P.sup Vertex.label + 1 + Encodable.encode r

theorem fresh_inj (P : Finset Vertex) : Function.Injective (fresh P) := by
  intro r t h
  apply Encodable.encode_injective
  unfold fresh at h
  omega

theorem label_lt_fresh {P : Finset Vertex} {x : Vertex} (hx : x ∈ P) (r : Request) :
    x.label < fresh P r := by
  have := Finset.le_sup (f := Vertex.label) hx
  unfold fresh
  omega

def copy (P : Finset Vertex) (r : Request) : Finset Vertex :=
  block (fresh P r) r.code r.shape

def grow (P : Finset Vertex) (R : Finset Request) : Finset Vertex :=
  P ∪ R.biUnion (copy P)

theorem grow_old {P : Finset Vertex} {R : Finset Request} :
    P ⊆ grow P R := fun _ h => Finset.mem_union_left _ h

theorem grow_new {P : Finset Vertex} {R : Finset Request} {r : Request} (hr : r ∈ R) :
    copy P r ⊆ grow P R :=
  fun _ h => Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨r, hr, h⟩)

theorem copy_not_old {P : Finset Vertex} {x : Vertex} {r : Request} (hx : x ∈ copy P r) :
    x ∉ P := by
  have he := congrArg Prod.fst (mem_block.mp hx).1
  intro h
  exact (ne_of_lt (label_lt_fresh h r)) he

theorem copy_full {P : Finset Vertex} {R : Finset Request} {x : Vertex} {r : Request}
    (hx : x ∈ grow P R) (hk : x.key = (fresh P r, r.code)) : x ∈ copy P r := by
  rw [grow, Finset.mem_union, Finset.mem_biUnion] at hx
  rcases hx with hx | ⟨t, _, ht⟩
  · exact False.elim ((ne_of_lt (label_lt_fresh hx r)) (congrArg Prod.fst hk))
  · have e := (mem_block.mp ht).1.symm.trans hk
    have := fresh_inj P (congrArg Prod.fst e)
    rwa [← this]

theorem grow_valid {s : Set ℕ} {P : Finset Vertex} (hP : Valid s P) {R : Finset Request}
    (hR : ∀ r ∈ R, Allowed s r.code r.shape) : Valid s (grow P R) := by
  intro l n
  by_cases he : ∃ r ∈ R, (l, n) = (fresh P r, r.code)
  · obtain ⟨r, hr, he⟩ := he
    cases Prod.mk.inj he with
    | intro hl hn =>
      subst l
      subst n
      apply (hR r hr).mono
      intro k hk
      exact (mem_block.mp (copy_full (mem_indices.mp hk) rfl)).2
  · apply (hP l n).mono
    intro k hk
    apply mem_indices.mpr
    have h := mem_indices.mp hk
    rw [grow, Finset.mem_union, Finset.mem_biUnion] at h
    rcases h with h | ⟨r, hr, h⟩
    · exact h
    · exact False.elim (he ⟨r, hr, (mem_block.mp h).1⟩)

def growDown {P : Finset Vertex} {R : Finset Request}
    (hR : ∀ r ∈ R, r.parent ∈ P) (x : Stage (grow P R)) : Stage P :=
  if h : x.val ∈ P then ⟨x.val, h⟩ else
    have hex : ∃ r ∈ R, x.val ∈ copy P r := by
      simpa only [grow, Finset.mem_union, Finset.mem_biUnion, h, false_or] using x.property
    ⟨hex.choose.parent, hR _ hex.choose_spec.1⟩

theorem growDown_new {P : Finset Vertex} {R : Finset Request}
    (hR : ∀ r ∈ R, r.parent ∈ P) {x : Stage (grow P R)} {r : Request}
    (hx : x.val ∈ copy P r) : (growDown hR x).val = r.parent := by
  unfold growDown
  rw [dif_neg (copy_not_old hx)]
  have hh : ∃ t ∈ R, x.val ∈ copy P t := by
    have h := x.property
    change x.val ∈ grow P R at h
    simpa only [grow, Finset.mem_union, Finset.mem_biUnion, copy_not_old hx, false_or] using h
  change hh.choose.parent = r.parent
  exact congrArg Request.parent (fresh_inj P (congrArg Prod.fst
    ((mem_block.mp hh.choose_spec.2).1.symm.trans (mem_block.mp hx).1)))

def growSplit {P : Finset Vertex} {R : Finset Request}
    (hR : ∀ r ∈ R, r.parent ∈ P) : Split P (grow P R) where
  up x := ⟨x.val, grow_old x.property⟩
  down := growDown hR
  left x := by unfold growDown; rw [dif_pos x.property]
  code _ := rfl
  index _ := rfl
  key _ _ := Iff.rfl
  full x y h := by
    have hy : y.val ∈ P ∪ R.biUnion (copy P) := y.property
    rw [Finset.mem_union, Finset.mem_biUnion] at hy
    rcases hy with hy | ⟨r, hr, hy⟩
    · exact ⟨⟨y.val, hy⟩, rfl⟩
    · exact False.elim ((ne_of_lt (label_lt_fresh x.property r))
        (congrArg Prod.fst (h.symm.trans (mem_block.mp hy).1)))
  collapse x y hk hx := by
    have hx' : x.val ∉ P := fun h => hx ⟨⟨x.val, h⟩, rfl⟩
    have h : x.val ∈ P ∪ R.biUnion (copy P) := x.property
    rw [Finset.mem_union, Finset.mem_biUnion] at h
    obtain ⟨r, hr, h⟩ := h.resolve_left hx'
    have h' := copy_full y.property (hk.symm.trans (mem_block.mp h).1)
    exact Subtype.ext ((growDown_new hR h).trans (growDown_new hR h').symm)

/-- Every finite list of valid requests for fresh blocks can be met at a common stage. -/
def Rich (s : Set ℕ) (T : Tower) : Prop :=
  ∀ i (R : Finset Request),
    (∀ r ∈ R, r.parent ∈ T.stage i ∧ Allowed s r.code r.shape) →
    ∃ (j : ℕ) (h : i ≤ j) (lab : Request → ℕ), Function.Injective lab ∧
      ∀ r ∈ R, ∀ y : Vertex,
        (y ∈ T.stage j ∧ y.key = (lab r, r.code) ↔ y ∈ block (lab r) r.code r.shape) ∧
        ∀ _hy : y ∈ block (lab r) r.code r.shape,
          y ∉ T.stage i ∧ ∃ hj : y ∈ T.stage j, (T.down h ⟨y, hj⟩).val = r.parent

def batch (s : Set ℕ) (P : Finset Vertex) (i : ℕ) : Finset Request :=
  (((Encodable.decode (α := Finset Request) i.unpair.1).getD ∅).filter
    fun r => r.parent ∈ P ∧ Allowed s r.code r.shape)

theorem batch_spec {s : Set ℕ} {P : Finset Vertex} {i : ℕ} {r : Request}
    (h : r ∈ batch s P i) : r.parent ∈ P ∧ Allowed s r.code r.shape :=
  (Finset.mem_filter.mp (show r ∈ _ from h)).2

def canonicalStage (s : Set ℕ) : ℕ → Finset Vertex
  | 0 => block 0 0 {0}
  | i+1 => grow (canonicalStage s i) (batch s (canonicalStage s i) i)

def canonical (s : Set ℕ) : Tower where
  stage := canonicalStage s
  step _ := growSplit (fun _ hr => (batch_spec hr).1)
  step_up _ _ := rfl

theorem canonical_valid (s : Set ℕ) (i : ℕ) : Valid s ((canonical s).stage i) := by
  change Valid s (canonicalStage s i)
  induction i with
  | zero =>
    intro l n
    by_cases h : (l, n) = (0, 0)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      apply (allowed_singleton s).mono
      intro k hk
      exact (mem_block.mp (mem_indices.mp hk)).2
    · have he : indices (canonicalStage s 0) (l, n) = ∅ := by
        apply Finset.eq_empty_iff_forall_notMem.mpr
        exact fun k hk => h (mem_block.mp (mem_indices.mp hk)).1
      rw [he]
      exact ⟨Finset.empty_subset _, fun hh => False.elim (by
        have h0 := hh (x := 0) (by simp [size])
        simp at h0)⟩
  | succ i ih =>
    exact grow_valid ih (fun r hr => (batch_spec hr).2)

theorem canonical_rich (s : Set ℕ) : Rich s (canonical s) := by
  intro i R hR
  let k := Nat.pair (Encodable.encode R) i
  have hik : i ≤ k := Nat.right_le_pair _ _
  let P := canonicalStage s k
  have hbatch : batch s P k = R := by
    unfold batch k
    rw [Nat.unpair_pair]
    simp only [Encodable.encodek, Option.getD_some]
    apply Finset.filter_eq_self.mpr
    intro r hr
    exact ⟨(canonical s).stage_mono hik (hR r hr).1, (hR r hr).2⟩
  refine ⟨k+1, Nat.le.step hik, fresh P, fresh_inj P, ?_⟩
  intro r hr y
  have hr' : r ∈ batch s P k := hbatch ▸ hr
  refine ⟨⟨fun h => copy_full h.1 h.2, fun h => ⟨grow_new hr' h, (mem_block.mp h).1⟩⟩, ?_⟩
  intro hy
  have hj : y ∈ (canonical s).stage (k+1) := grow_new hr' hy
  refine ⟨fun h => copy_not_old hy ((canonical s).stage_mono hik h), hj, ?_⟩
  have he : (((canonical s).step k).down ⟨y, hj⟩).val = r.parent := growDown_new (fun _ hr => (batch_spec hr).1) hy
  have hp : r.parent ∈ (canonical s).stage i := (hR r hr).1
  change (((canonical s).link (Nat.le.step hik)).down ⟨y, hj⟩).val = _
  rw [Tower.link_succ]
  change ((canonical s).down hik (((canonical s).step k).down ⟨y, hj⟩)).val = _
  rw [Tower.down_of_mem _ _ _ (he.symm ▸ hp)]
  exact he

namespace Split

variable {P Q : Finset Vertex}

theorem injective_of_keys {u : Stage P → Stage Q}
    (hi : ∀ x, (u x).val.index = x.val.index)
    (hk : ∀ x y, (u x).val.key = (u y).val.key ↔ x.val.key = y.val.key) :
    Function.Injective u := by
  intro x y he
  have h := (hk x y).mp (congrArg (fun z => z.val.key) he)
  exact Subtype.ext (Vertex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    ((hi x).symm.trans ((congrArg (fun z => z.val.index) he).trans (hi y))))

def ofSection (u : Stage P → Stage Q) (c : Stage Q → Stage P)
    (hc : ∀ x, (u x).val.code = x.val.code)
    (hi : ∀ x, (u x).val.index = x.val.index)
    (hk : ∀ x y, (u x).val.key = (u y).val.key ↔ x.val.key = y.val.key)
    (hf : ∀ x (y : Stage Q), y.val.key = (u x).val.key → y ∈ Set.range u)
    (hcoll : ∀ x y, x.val.key = y.val.key → x ∉ Set.range u → c x = c y) : Split P Q where
  up := u
  down y := if h : y ∈ Set.range u then h.choose else c y
  left x := by
    have h : u x ∈ Set.range u := ⟨x, rfl⟩
    dsimp only
    rw [dif_pos h]
    exact injective_of_keys hi hk h.choose_spec
  code := hc
  index := hi
  key := hk
  full := hf
  collapse x y he hx := by
    have hy : y ∉ Set.range u := by
      rintro ⟨b, rfl⟩
      exact hx (hf b x he)
    rw [dif_neg hx, dif_neg hy, hcoll x y he hx]

end Split

theorem factor {s : Set ℕ} (T : Tower) (hT : Rich s T) (i : ℕ)
    (B : Finset Vertex) (hB : Valid s B) (f : Split (T.stage i) B) :
    ∃ (j : ℕ) (h : i ≤ j) (g : Split B (T.stage j)),
      ∀ y, f.down (g.down y) = T.down h y := by
  let req (b : Stage B) : Request :=
    ⟨(f.down b).val, b.val.code, indices B b.val.key, b.val.label⟩
  let R : Finset Request := (B.attach.filter fun b => b ∉ Set.range f.up).image req
  have req_mem (b : Stage B) (hb : b ∉ Set.range f.up) : req b ∈ R :=
    Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_attach _ _, hb⟩, rfl⟩
  obtain ⟨j, h, lab, hlab, hr⟩ := hT i R (by
    intro r hr
    obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨(f.down b).property, hB _ _⟩)
  let a := T.link h
  let clone (b : Stage B) : Vertex := ⟨lab (req b), b.val.code, b.val.index⟩
  have clone_mem (b : Stage B) : clone b ∈ block (lab (req b)) (req b).code (req b).shape :=
    mem_block.mpr ⟨rfl, mem_indices.mpr (by cases b with | mk v hv => cases v; exact hv)⟩
  have cloned (b : Stage B) (hb : b ∉ Set.range f.up) :=
    (hr _ (req_mem b hb) (clone b)).2 (clone_mem b)
  let u (b : Stage B) : Stage (T.stage j) :=
    if hb : b ∈ Set.range f.up then a.up (f.down b)
    else ⟨clone b, (cloned b hb).2.choose⟩
  have req_eq (b c : Stage B) (hk : b.val.key = c.val.key) (hb : b ∉ Set.range f.up) :
      req b = req c := by
    have hd := f.collapse b c hk hb
    have ⟨h₁, h₂⟩ := Prod.mk.inj hk
    simp only [req, hd, h₁, h₂, hk]
  have proj (b : Stage B) : a.down (u b) = f.down b := by
    unfold u
    split
    · exact a.left _
    · rename_i hb
      exact Subtype.ext (cloned b hb).2.choose_spec
  have hcode (b : Stage B) : (u b).val.code = b.val.code := by
    unfold u
    split
    · rename_i hb
      obtain ⟨x, rfl⟩ := hb
      rw [a.code, f.left, f.code]
    · rfl
  have hindex (b : Stage B) : (u b).val.index = b.val.index := by
    unfold u
    split
    · rename_i hb
      obtain ⟨x, rfl⟩ := hb
      rw [a.index, f.left, f.index]
    · rfl
  have notLive (b c : Stage B) (hb : b ∈ Set.range f.up) (hc : c ∉ Set.range f.up) :
      (u b).val.key ≠ (u c).val.key ∧ b.val.key ≠ c.val.key := by
    constructor
    · intro he
      simp only [u, dif_pos hb, dif_neg hc] at he
      obtain ⟨x, hx⟩ := a.full _ ⟨clone c, (cloned c hc).2.choose⟩ he.symm
      exact (cloned c hc).1 (by
        have he : clone c = x.val :=
          (congrArg (fun z : Stage (T.stage j) => z.val) hx).symm.trans (T.link_up h x)
        rw [he]
        exact x.property)
    · intro he
      obtain ⟨x, rfl⟩ := hb
      exact hc (f.full x c he.symm)
  have hkey (b c : Stage B) : (u b).val.key = (u c).val.key ↔ b.val.key = c.val.key := by
    by_cases hb : b ∈ Set.range f.up <;> by_cases hc : c ∈ Set.range f.up
    · obtain ⟨x, rfl⟩ := hb
      obtain ⟨y, rfl⟩ := hc
      simpa only [u, dif_pos (show f.up x ∈ Set.range f.up from ⟨x, rfl⟩),
        dif_pos (show f.up y ∈ Set.range f.up from ⟨y, rfl⟩), f.left x, f.left y] using
        (a.key x y).trans (f.key x y).symm
    · exact iff_of_false (notLive b c hb hc).1 (notLive b c hb hc).2
    · exact iff_of_false (Ne.symm (notLive c b hc hb).1) (Ne.symm (notLive c b hc hb).2)
    · simp only [u, dif_neg hb, dif_neg hc]
      change (lab (req b), b.val.code) = (lab (req c), c.val.code) ↔ _
      constructor
      · intro he
        have hh := hlab (congrArg Prod.fst he)
        exact Prod.ext (congrArg Request.id hh) (congrArg Request.code hh)
      · intro he
        have hc' : b.val.code = c.val.code := congrArg Prod.snd he
        exact Prod.ext (congrArg lab (req_eq b c he hb)) hc'
  have hfull (b : Stage B) (y : Stage (T.stage j)) (he : y.val.key = (u b).val.key) :
      y ∈ Set.range u := by
    by_cases hb : b ∈ Set.range f.up
    · rw [show u b = a.up (f.down b) by exact dif_pos hb] at he
      obtain ⟨x, rfl⟩ := a.full _ y he
      exact ⟨f.up x, by
        simp only [u, dif_pos (show f.up x ∈ Set.range f.up from ⟨x, rfl⟩), f.left x]⟩
    · simp only [u, dif_neg hb] at he
      have hy := ((hr _ (req_mem b hb) y.val).1.mp ⟨y.property, he⟩)
      let c : Stage B := ⟨⟨b.val.label, b.val.code, y.val.index⟩,
        mem_indices.mp (mem_block.mp hy).2⟩
      have hk : c.val.key = b.val.key := rfl
      have hc : c ∉ Set.range f.up := by
        rintro ⟨x, hx⟩
        exact hb (f.full x b (hk.symm.trans (congrArg (fun z => z.val.key) hx).symm))
      refine ⟨c, Subtype.ext ?_⟩
      simp only [u, dif_neg hc]
      exact Vertex.ext ((congrArg lab (req_eq c b hk hc)).trans (congrArg Prod.fst he).symm)
        (congrArg Prod.snd he).symm rfl
  have covered (x : Stage (T.stage i)) : a.up x ∈ Set.range u := by
    refine ⟨f.up x, ?_⟩
    simp only [u, dif_pos (show f.up x ∈ Set.range f.up from ⟨x, rfl⟩), f.left x]
  let g := Split.ofSection u (f.up ∘ a.down) hcode hindex hkey hfull (by
    intro x y hk hx
    apply congrArg f.up
    exact a.collapse x y hk (fun ⟨z, hz⟩ => hx (hz ▸ covered z)))
  refine ⟨j, h, g, fun y => ?_⟩
  dsimp only [g, Split.ofSection]
  split
  · rename_i hY
    exact (proj hY.choose).symm.trans (congrArg a.down hY.choose_spec)
  · exact f.left _

theorem factor_later {s : Set ℕ} (T : Tower) (hT : Rich s T) (i : ℕ)
    (B : Finset Vertex) (hB : Valid s B) (f : Split (T.stage i) B) :
    ∃ (j : ℕ) (h : i < j) (g : Split B (T.stage j)),
      ∀ y, f.down (g.down y) = T.down h.le y := by
  obtain ⟨j, h, g, hg⟩ := factor T hT i B hB f
  refine ⟨j+1, by omega, g.trans (T.step j), fun y => ?_⟩
  change f.down (g.down ((T.step j).down y)) = _
  rw [hg]
  unfold Tower.down
  rw [T.link_succ h]
  rfl

def stageIncl {P Q : Finset Vertex} (h : P ⊆ Q) (x : Stage P) : Stage Q :=
  ⟨x.val, h x.property⟩

def Split.restrict {P Q P' Q' : Finset Vertex} (f : Split P Q)
    (hp : P' ⊆ P) (hq : Q' ⊆ Q)
    (h : ∀ y : Stage Q, y.val ∈ Q' ↔ (f.down y).val ∈ P') : Split P' Q' where
  up x := ⟨(f.up (stageIncl hp x)).val, (h _).mpr (by rw [f.left]; exact x.property)⟩
  down y := ⟨(f.down (stageIncl hq y)).val, (h _).mp y.property⟩
  left x := Subtype.ext (congrArg (fun z : Stage P => z.val) (f.left (stageIncl hp x)))
  code x := f.code (stageIncl hp x)
  index x := f.index (stageIncl hp x)
  key x y := f.key (stageIncl hp x) (stageIncl hp y)
  full x y he := by
    obtain ⟨z, hz⟩ := f.full (stageIncl hp x) (stageIncl hq y) he
    have hz' : z.val ∈ P' := by
      have hy := (h (stageIncl hq y)).mp y.property
      rwa [← hz, f.left] at hy
    exact ⟨⟨z.val, hz'⟩, Subtype.ext (congrArg (fun z : Stage Q => z.val) hz)⟩
  collapse x y he hx := by
    apply Subtype.ext
    apply congrArg (fun z : Stage P => z.val)
    apply f.collapse (stageIncl hq x) (stageIncl hq y) he
    rintro ⟨z, hz⟩
    have hy := (h (stageIncl hq x)).mp x.property
    rw [← hz, f.left] at hy
    exact hx ⟨⟨z.val, hy⟩, Subtype.ext (congrArg (fun z : Stage Q => z.val) hz)⟩

namespace Tower

variable (T : Tower) (i : ℕ) (D : Finset Vertex)

def cutStage (n : ℕ) : Finset Vertex :=
  (T.stage (i+n)).filter fun x =>
    ∃ h : x ∈ T.stage (i+n), (T.down (Nat.le_add_right i n) ⟨x, h⟩).val ∈ D

theorem cut_subset (n : ℕ) : T.cutStage i D n ⊆ T.stage (i+n) :=
  Finset.filter_subset _ _

theorem mem_cut (n : ℕ) (x : Stage (T.stage (i+n))) :
    x.val ∈ T.cutStage i D n ↔ (T.down (Nat.le_add_right i n) x).val ∈ D := by
  rw [cutStage, Finset.mem_filter]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.property, x.property, h⟩⟩

def cut : Tower where
  stage := T.cutStage i D
  step n := (T.step (i+n)).restrict (T.cut_subset i D n) (T.cut_subset i D (n+1)) (by
    intro x
    rw [T.mem_cut i D (n+1) x, T.mem_cut i D n ((T.step (i+n)).down x)]
    have h := T.down_comp (Nat.le_add_right i n) (Nat.le_succ (i+n)) x
    have he : T.down (Nat.le_succ (i+n)) = (T.step (i+n)).down := by
      unfold down
      rw [T.link_succ (le_refl (i+n)), T.link_refl]
      rfl
    rw [he] at h
    rw [h])
  step_up n x := T.step_up (i+n) (stageIncl (T.cut_subset i D n) x)

theorem cut_down {n m : ℕ} (h : n ≤ m) (x : Stage ((T.cut i D).stage m)) :
    stageIncl (T.cut_subset i D n) ((T.cut i D).down h x) =
      T.down (Nat.add_le_add_left h i) (stageIncl (T.cut_subset i D m) x) := by
  induction h with
  | refl => simp
  | step h ih =>
      unfold down
      rw [(T.cut i D).link_succ h, T.link_succ (Nat.add_le_add_left h i)]
      exact ih (((T.cut i D).step _).down x)

variable {T i D}

theorem cut_valid {s : Set ℕ} (hv : ∀ j, Valid s (T.stage j)) (n : ℕ) :
    Valid s ((T.cut i D).stage n) := (hv _).mono (T.cut_subset i D n)

theorem cut_rich {s : Set ℕ} (ht : Rich s T) : Rich s (T.cut i D) := by
  intro n R hR
  obtain ⟨j, h, lab, hlab, hr⟩ := ht (i+n) R (by
    intro r hr
    exact ⟨T.cut_subset i D n (hR r hr).1, (hR r hr).2⟩)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le ((Nat.le_add_right i n).trans h)
  have hnm : n ≤ m := by omega
  refine ⟨m, hnm, lab, hlab, fun r hRr y => ?_⟩
  have H := hr r hRr y
  have hnew (hy : y ∈ block (lab r) r.code r.shape) : ∃ hy' : y ∈ (T.cut i D).stage m,
      (T.down h ⟨y, T.cut_subset i D m hy'⟩).val = r.parent := by
    obtain ⟨_, hj, hj'⟩ := H.2 hy
    refine ⟨(T.mem_cut i D m ⟨y, hj⟩).mpr ?_, hj'⟩
    have hp := (T.mem_cut i D n ⟨r.parent, T.cut_subset i D n (hR r hRr).1⟩).mp (hR r hRr).1
    rw [← T.down_comp (Nat.le_add_right i n) h]
    exact (show T.down h ⟨y, hj⟩ = ⟨r.parent, _⟩ from Subtype.ext hj') ▸ hp
  refine ⟨⟨fun hy => H.1.mp ⟨T.cut_subset i D m hy.1, hy.2⟩,
    fun hy => ⟨(hnew hy).choose, (mem_block.mp hy).1⟩⟩, ?_⟩
  intro hy
  obtain ⟨hy', hy''⟩ := hnew hy
  exact ⟨fun he => (H.2 hy).1 (T.cut_subset i D n he), hy',
    (congrArg Subtype.val (T.cut_down i D hnm ⟨y, hy'⟩)).trans hy''⟩

end Tower

def base : Finset Vertex := block 0 0 {0}

def root : Stage base := ⟨⟨0, 0, 0⟩, by simp [base, Vertex.key]⟩

theorem root_eq (x : Stage base) : x = root := by
  have ⟨h, hk⟩ := mem_block.mp x.property
  exact Subtype.ext (Vertex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
    (Finset.mem_singleton.mp hk))

theorem start {s : Set ℕ} {T : Tower} (hT : Rich s T) {i : ℕ} (x : Stage (T.stage i)) :
    ∃ j, Nonempty (Split base (T.stage j)) := by
  let r : Request := ⟨x.val, 0, {0}, 0⟩
  obtain ⟨j, _, lab, _, hr⟩ := hT i {r} (by
    intro t ht
    rw [Finset.mem_singleton.mp ht]
    exact ⟨x.property, allowed_singleton s⟩)
  have H := hr r (Finset.mem_singleton_self r)
  let v : Vertex := ⟨lab r, 0, 0⟩
  have hv : v ∈ T.stage j := ((H v).1.mpr (by simp [v, r, Vertex.key])).1
  refine ⟨j, ⟨{
    up := fun _ => ⟨v, hv⟩
    down := fun _ => root
    left := fun y => (root_eq y).symm
    code := fun y => by rw [root_eq y]; rfl
    index := fun y => by rw [root_eq y]; rfl
    key := fun a b => by rw [root_eq a, root_eq b]; simp
    full := ?_
    collapse := fun _ _ _ _ => rfl }⟩⟩
  intro z y he
  have h := ((H y.val).1.mp ⟨y.property, he⟩)
  refine ⟨root, Subtype.ext (Vertex.ext ?_ ?_ ?_)⟩
  · exact (congrArg Prod.fst he).symm
  · exact (congrArg Prod.snd he).symm
  · exact (Finset.mem_singleton.mp (mem_block.mp h).2).symm

namespace Tower

variable (T : Tower)

abbrev Point := {p : ∀ n, Stage (T.stage n) // ∀ i j (h : i ≤ j), T.down h (p j) = p i}

def eval (i : ℕ) (p : T.Point) : Stage (T.stage i) := p.val i

theorem eval_comp {i j : ℕ} (h : i ≤ j) (p : T.Point) :
    T.down h (T.eval j p) = T.eval i p := p.property i j h

def started (i : ℕ) (x : Stage (T.stage i)) : T.Point := by
  let p (j : ℕ) : Stage (T.stage j) :=
    if h : j ≤ i then T.down h x else (T.link (le_of_not_ge h)).up x
  refine ⟨p, fun j k hjk => ?_⟩
  by_cases hk : k ≤ i
  · simp only [p, dif_pos hk, dif_pos (hjk.trans hk), T.down_comp]
  · by_cases hj : j ≤ i
    · simp only [p, dif_neg hk, dif_pos hj, ← T.down_comp hj (le_of_not_ge hk)]
      change T.down hj ((T.link (le_of_not_ge hk)).down ((T.link (le_of_not_ge hk)).up x)) = _
      rw [(T.link (le_of_not_ge hk)).left x]
    · simp only [p, dif_neg hk, dif_neg hj]
      have hmem : ((T.link (le_of_not_ge hk)).up x).val ∈ T.stage j := by
        rw [T.link_up]
        exact T.stage_mono (le_of_not_ge hj) x.property
      rw [T.down_of_mem _ _ hmem]
      exact Subtype.ext ((T.link_up _ _).trans (T.link_up _ _).symm)

@[simp] theorem eval_started (i : ℕ) (x : Stage (T.stage i)) :
    T.eval i (T.started i x) = x := by simp [eval, started]

theorem eval_surj (i : ℕ) : Function.Surjective (T.eval i) :=
  fun x => ⟨T.started i x, T.eval_started i x⟩

def pull {α β : Type} [Preorder α] [Preorder β] (f : β → α) (hf : Monotone f)
    (U : LowerSet α) : LowerSet β := ⟨f ⁻¹' (U : Set α), U.lower.preimage hf⟩

theorem pull_le {α β : Type} [Preorder α] [Preorder β] (f : β → α)
    (hf : Monotone f) (hs : Function.Surjective f) (U V : LowerSet α) :
    pull f hf U ≤ pull f hf V ↔ U ≤ V := by
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := hs x
    exact @h y hx
  · exact fun h _ hx => h hx

def raise {i j : ℕ} (h : i ≤ j) (U : LowerSet (Stage (T.stage i))) :
    LowerSet (Stage (T.stage j)) := pull (T.down h) (T.link h).mono U

@[simp] theorem raise_refl (i : ℕ) (U : LowerSet (Stage (T.stage i))) :
    T.raise (le_refl i) U = U := by
  apply LowerSet.ext
  ext x
  change T.down (le_refl i) x ∈ U ↔ x ∈ U
  rw [T.down_refl]

theorem raise_comp {i j k : ℕ} (h : i ≤ j) (g : j ≤ k) (U : LowerSet (Stage (T.stage i))) :
    T.raise g (T.raise h U) = T.raise (h.trans g) U := by
  apply LowerSet.ext
  ext x
  change T.down h (T.down g x) ∈ U ↔ T.down (h.trans g) x ∈ U
  rw [T.down_comp]

/-- The increasing union of the finite lattices of lower sets. -/
abbrev L := {U : Set T.Point // ∃ (i : ℕ) (V : LowerSet (Stage (T.stage i))), U = T.eval i ⁻¹' (V : Set _)}

def finiteSet (i : ℕ) (V : LowerSet (Stage (T.stage i))) : T.L :=
  ⟨T.eval i ⁻¹' (V : Set _), ⟨i, V, rfl⟩⟩

theorem finiteSet_raise {i j : ℕ} (h : i ≤ j) (U : LowerSet (Stage (T.stage i))) :
    T.finiteSet j (T.raise h U) = T.finiteSet i U := by
  apply Subtype.ext
  ext x
  change T.down h (T.eval j x) ∈ U ↔ T.eval i x ∈ U
  rw [T.eval_comp]

theorem repr (x : T.L) (i : ℕ) :
    ∃ j, i ≤ j ∧ ∃ U, x = T.finiteSet j U := by
  obtain ⟨j, U, h⟩ := x.property
  exact ⟨max i j, le_max_left _ _, T.raise (le_max_right i j) U,
    (Subtype.ext h).trans (T.finiteSet_raise (le_max_right i j) U).symm⟩

theorem repr_two (x y : T.L) : ∃ i U V, x = T.finiteSet i U ∧ y = T.finiteSet i V := by
  obtain ⟨j, _, U, hU⟩ := T.repr x 0
  obtain ⟨i, hi, V, hV⟩ := T.repr y j
  exact ⟨i, T.raise hi U, V, hU.trans (T.finiteSet_raise hi U).symm, hV⟩

instance : Lattice T.L where
  sup x y := ⟨x.val ∪ y.val, by
    obtain ⟨i, U, V, rfl, rfl⟩ := T.repr_two x y
    exact ⟨i, U ⊔ V, rfl⟩⟩
  inf x y := ⟨x.val ∩ y.val, by
    obtain ⟨i, U, V, rfl, rfl⟩ := T.repr_two x y
    exact ⟨i, U ⊓ V, rfl⟩⟩
  le_sup_left _ _ := Set.subset_union_left
  le_sup_right _ _ := Set.subset_union_right
  sup_le _ _ _ := Set.union_subset
  inf_le_left _ _ := Set.inter_subset_left
  inf_le_right _ _ := Set.inter_subset_right
  le_inf _ _ _ := Set.subset_inter

instance : BoundedOrder T.L where
  top := T.finiteSet 0 ⊤
  bot := T.finiteSet 0 ⊥
  le_top _ _ _ := trivial
  bot_le _ _ h := h.elim

theorem finiteSet_le (i : ℕ) (U V : LowerSet (Stage (T.stage i))) :
    T.finiteSet i U ≤ T.finiteSet i V ↔ U ≤ V := by
  constructor
  · intro h x hx
    obtain ⟨y, rfl⟩ := T.eval_surj i x
    exact @h y hx
  · exact fun h _ hx => h hx

def stageHom (i : ℕ) : BoundedLatticeHom (LowerSet (Stage (T.stage i))) T.L where
  toFun := T.finiteSet i
  map_sup' _ _ := Subtype.ext rfl
  map_inf' _ _ := Subtype.ext rfl
  map_top' := Subtype.ext rfl
  map_bot' := Subtype.ext rfl

instance : Countable T.L := by
  let f : (Σ i, LowerSet (Stage (T.stage i))) → T.L := fun z => T.finiteSet z.1 z.2
  have (i : ℕ) : Countable (LowerSet (Stage (T.stage i))) :=
    (SetLike.coe_injective : Function.Injective (fun U : LowerSet (Stage (T.stage i)) =>
      (U : Set (Stage (T.stage i))))).countable
  exact Function.Surjective.countable (f := f) (fun x => by
    obtain ⟨i, U, hx⟩ := x.property
    exact ⟨⟨i, U⟩, (Subtype.ext hx).symm⟩)

/-- Compatible order embeddings on a cofinal sequence of finite levels with jointly
surjective images induce an order isomorphism of the union. -/
def isoFromStages {β : Type} [PartialOrder β] {I : ℕ → ℕ} (hm : Monotone I)
    (hc : ∀ i, ∃ k, i ≤ I k)
    (e : ∀ k, LowerSet (Stage (T.stage (I k))) ↪o β)
    (he : ∀ k l (h : k ≤ l) U, e l (T.raise (hm h) U) = e k U)
    (hs : ∀ y, ∃ k U, e k U = y) : T.L ≃o β := by
  have repr (x : T.L) : ∃ k U, x = T.finiteSet (I k) U := by
    obtain ⟨i, U, h⟩ := x.property
    obtain ⟨k, hk⟩ := hc i
    exact ⟨k, T.raise hk U, (Subtype.ext h).trans (T.finiteSet_raise hk U).symm⟩
  choose k U hU using repr
  have compare (a b : ℕ) (V : LowerSet (Stage (T.stage (I a))))
      (W : LowerSet (Stage (T.stage (I b)))) :
      e a V ≤ e b W ↔ T.finiteSet (I a) V ≤ T.finiteSet (I b) W := by
    rw [← he a (max a b) (le_max_left _ _) V, ← he b (max a b) (le_max_right _ _) W]
    rw [← T.finiteSet_raise (hm (le_max_left a b)) V,
      ← T.finiteSet_raise (hm (le_max_right a b)) W, T.finiteSet_le]
    exact (e (max a b)).le_iff_le
  let f : T.L → β := fun x => e (k x) (U x)
  have hf (x y : T.L) : f x ≤ f y ↔ x ≤ y := by
    dsimp only [f]
    rw [compare, ← hU x, ← hU y]
  refine { Equiv.ofBijective f ⟨?_, ?_⟩ with map_rel_iff' := fun {x y} => hf x y }
  · intro x y h
    exact le_antisymm ((hf x y).mp h.le) ((hf y x).mp h.ge)
  · intro y
    obtain ⟨i, V, rfl⟩ := hs y
    let x := T.finiteSet (I i) V
    have h := compare (k x) i (U x) V
    have h' := compare i (k x) V (U x)
    refine ⟨x, le_antisymm (h.mpr ?_) (h'.mpr ?_)⟩
    · rw [← hU x]
    · rw [← hU x]

end Tower

structure Bridge (A B : Tower) where
  i : ℕ
  j : ℕ
  f : Split (A.stage i) (B.stage j)

structure Advance {A B : Tower} (w : Bridge A B) where
  next : Bridge A B
  back : Split (B.stage w.j) (A.stage next.i)
  hi : w.i < next.i
  hj : w.j < next.j
  left : ∀ x, w.f.down (back.down x) = A.down hi.le x
  right : ∀ y, back.down (next.f.down y) = B.down hj.le y

def advance {s : Set ℕ} {A B : Tower} (ra : Rich s A) (rb : Rich s B)
    (va : ∀ i, Valid s (A.stage i)) (vb : ∀ j, Valid s (B.stage j))
    (w : Bridge A B) : Advance w := Classical.choice (by
  obtain ⟨i, hi, g, hg⟩ := factor_later A ra w.i (B.stage w.j) (vb _) w.f
  obtain ⟨j, hj, f, hf⟩ := factor_later B rb w.j (A.stage i) (va _) g
  exact ⟨⟨⟨i, j, f⟩, g, hi, hj, hg, hf⟩⟩)

def bridgeSeq {A B : Tower} (next : ∀ w : Bridge A B, Advance w)
    (w : Bridge A B) : ℕ → Bridge A B
  | 0 => w
  | k+1 => (next (bridgeSeq next w k)).next

theorem mono_cofinal {f : ℕ → ℕ} (h : ∀ k, f k < f (k+1)) :
    Monotone f ∧ ∀ k, k ≤ f k := by
  refine ⟨monotone_nat_of_le_succ (fun i => (h i).le), fun k => ?_⟩
  induction k with
  | zero => omega
  | succ k ih => have := h k; omega

def bridgeIso {A B : Tower} (next : ∀ w : Bridge A B, Advance w) (w : Bridge A B) :
    A.L ≃o B.L := by
  let W := bridgeSeq next w
  let I (k : ℕ) := (W k).i
  let J (k : ℕ) := (W k).j
  have ⟨mi, ci⟩ := mono_cofinal (f := I) (fun k => (next (W k)).hi)
  have ⟨mj, cj⟩ := mono_cofinal (f := J) (fun k => (next (W k)).hj)
  let e (k : ℕ) : LowerSet (Stage (A.stage (I k))) ↪o B.L :=
    { toFun := fun U => B.finiteSet (J k) (Tower.pull (W k).f.down (W k).f.mono U)
      inj' := by
        intro X Y h
        exact le_antisymm
          ((Tower.pull_le _ _ (W k).f.surj _ _).mp ((B.finiteSet_le _ _ _).mp h.le))
          ((Tower.pull_le _ _ (W k).f.surj _ _).mp ((B.finiteSet_le _ _ _).mp h.ge))
      map_rel_iff' := fun {X Y} =>
        (B.finiteSet_le _ _ _).trans (Tower.pull_le _ _ (W k).f.surj X Y) }
  have compat (k : ℕ) (U : LowerSet (Stage (A.stage (I k)))) :
      e (k+1) (A.raise (mi (Nat.le_succ k)) U) = e k U := by
    change B.finiteSet (J (k+1)) _ = B.finiteSet (J k) _
    rw [← B.finiteSet_raise (mj (Nat.le_succ k))]
    congr 1
    apply LowerSet.ext
    ext x
    change A.down (mi (Nat.le_succ k)) ((W (k+1)).f.down x) ∈ U ↔
      (W k).f.down (B.down (mj (Nat.le_succ k)) x) ∈ U
    exact Iff.of_eq (congrArg (fun z => z ∈ U)
      (((next (W k)).left ((W (k+1)).f.down x)).symm.trans
        (congrArg (W k).f.down ((next (W k)).right x))))
  refine A.isoFromStages mi (fun i => ⟨i, ci i⟩) e (fun k l h U => ?_) (fun x => ?_)
  · induction h with
    | refl => simp
    | step h ih =>
      rw [← A.raise_comp (mi h) (mi (Nat.le_succ _)), compat, ih]
  · obtain ⟨j, V, hV⟩ := x.property
    let V' := B.raise (cj j) V
    let g := (next (W j)).back
    refine ⟨j+1, Tower.pull g.down g.mono V', ?_⟩
    change B.finiteSet (J (j+1)) _ = x
    have eqx : x = B.finiteSet j V := Subtype.ext hV
    rw [eqx, ← B.finiteSet_raise (cj j), ← B.finiteSet_raise (mj (Nat.le_succ j))]
    congr 1
    apply LowerSet.ext
    ext y
    change g.down ((W (j+1)).f.down y) ∈ V' ↔ B.down (mj (Nat.le_succ j)) y ∈ V'
    exact Iff.of_eq (congrArg (fun z => z ∈ V') ((next (W j)).right y))

def lowerDifference {P : Finset Vertex} (U V : LowerSet (Stage P)) : Finset Vertex :=
  P.filter fun x => ∃ hx : x ∈ P, (⟨x, hx⟩ : Stage P) ∈ V ∧ (⟨x, hx⟩ : Stage P) ∉ U

theorem mem_difference {P : Finset Vertex} (U V : LowerSet (Stage P)) (x : Stage P) :
    x.val ∈ lowerDifference U V ↔ x ∈ V ∧ x ∉ U := by
  rw [lowerDifference, Finset.mem_filter]
  exact ⟨fun ⟨_, _, h⟩ => h, fun h => ⟨x.property, x.property, h⟩⟩

section Fill

variable {P D : Finset Vertex} (hd : D ⊆ P) {U V : LowerSet (Stage P)} (hu : U ≤ V)
  (hm : ∀ x : Stage P, x.val ∈ D ↔ x ∈ V ∧ x ∉ U)

def fill (W : LowerSet (Stage D)) : LowerSet (Stage P) :=
  ⟨(U : Set _) ∪ stageIncl hd '' (W : Set _), by
    intro x y h hx
    rcases hx with hx | ⟨z, hz, rfl⟩
    · exact Or.inl (U.lower h hx)
    · by_cases hy : y ∈ U
      · exact Or.inl hy
      · have hv := V.lower h ((hm (stageIncl hd z)).mp z.property).1
        exact Or.inr ⟨⟨y.val, (hm y).mpr ⟨hv, hy⟩⟩, W.lower h hz, rfl⟩⟩

theorem fill_lower (W : LowerSet (Stage D)) : U ≤ fill hd hm W := fun _ h => Or.inl h

include hu in
theorem fill_upper (W : LowerSet (Stage D)) : fill hd hm W ≤ V := by
  intro x h
  rcases h with h | ⟨y, _, rfl⟩
  · exact hu h
  · exact ((hm _).mp y.property).1

theorem fill_le (W W' : LowerSet (Stage D)) :
    fill hd hm W ≤ fill hd hm W' ↔ W ≤ W' := by
  constructor
  · intro h x hx
    have H := h (show stageIncl hd x ∈ fill hd hm W from Or.inr ⟨x, hx, rfl⟩)
    rcases H with H | ⟨y, hy, he⟩
    · exact False.elim (((hm _).mp x.property).2 H)
    · exact (Subtype.ext (congrArg (fun z : Stage P => z.val) he) : y = x) ▸ hy
  · intro h x hx
    rcases hx with hx | ⟨y, hy, rfl⟩
    · exact Or.inl hx
    · exact Or.inr ⟨y, h hy, rfl⟩

theorem fill_surj (W : LowerSet (Stage P)) (h₁ : U ≤ W) (h₂ : W ≤ V) :
    ∃ Z, fill hd hm Z = W := by
  refine ⟨Tower.pull (stageIncl hd) (fun _ _ h => h) W, LowerSet.ext ?_⟩
  ext x
  constructor
  · rintro (h | ⟨y, hy, rfl⟩)
    · exact h₁ h
    · exact hy
  · intro hx
    by_cases h : x ∈ U
    · exact Or.inl h
    · exact Or.inr ⟨⟨x.val, (hm x).mpr ⟨h₂ hx, h⟩⟩, hx, rfl⟩

end Fill

namespace Tower

variable (T : Tower) (i : ℕ) (U V : LowerSet (Stage (T.stage i)))

theorem cut_match (n : ℕ) (x : Stage (T.stage (i+n))) :
    x.val ∈ T.cutStage i (lowerDifference U V) n ↔
      x ∈ T.raise (Nat.le_add_right i n) V ∧ x ∉ T.raise (Nat.le_add_right i n) U :=
  (T.mem_cut i _ n x).trans (mem_difference U V _)

def intervalCut (hu : U ≤ V) :
    (T.cut i (lowerDifference U V)).L ≃o Set.Icc (T.finiteSet i U) (T.finiteSet i V) := by
  let D := lowerDifference U V
  let C := T.cut i D
  let lift (n : ℕ) (W : LowerSet (Stage (C.stage n))) :=
    fill (T.cut_subset i D n) (T.cut_match i U V n) W
  let e (n : ℕ) :
      LowerSet (Stage (C.stage n)) ↪o Set.Icc (T.finiteSet i U) (T.finiteSet i V) :=
    OrderEmbedding.ofMapLEIff
      (fun W => ⟨T.finiteSet (i+n) (lift n W), by
        rw [← T.finiteSet_raise (Nat.le_add_right i n) U, ← T.finiteSet_raise (Nat.le_add_right i n) V]
        exact ⟨(T.finiteSet_le _ _ _).mpr (fill_lower _ _ W),
          (T.finiteSet_le _ _ _).mpr (fill_upper _ ((pull_le _ _ (T.link _).surj _ _).mpr hu) _ W)⟩⟩)
      (fun X Y => (T.finiteSet_le _ _ _).trans (fill_le _ _ X Y))
  refine C.isoFromStages (I := id) monotone_id (fun k => ⟨k, le_rfl⟩) e ?_ ?_
  · intro k l h W
    apply Subtype.ext
    change T.finiteSet (i+l) (lift l (C.raise h W)) = T.finiteSet (i+k) (lift k W)
    rw [← T.finiteSet_raise (Nat.add_le_add_left h i)]
    congr 1
    apply LowerSet.ext
    ext x
    change (T.down (Nat.le_add_right i l) x ∈ U ∨
      ∃ y ∈ C.raise h W, stageIncl (T.cut_subset i D l) y = x) ↔
      (T.down (Nat.le_add_right i k) (T.down (Nat.add_le_add_left h i) x) ∈ U ∨
        ∃ y ∈ W, stageIncl (T.cut_subset i D k) y = T.down (Nat.add_le_add_left h i) x)
    rw [T.down_comp]
    apply or_congr Iff.rfl
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨C.down h y, hy, T.cut_down i D h y⟩
    · rintro ⟨y, hy, he⟩
      have hy' := (T.mem_cut i D k (stageIncl (T.cut_subset i D k) y)).mp y.property
      rw [he, T.down_comp] at hy'
      let z : Stage (C.stage l) := ⟨x.val, (T.mem_cut i D l x).mpr hy'⟩
      refine ⟨z, ?_, rfl⟩
      change C.down h z ∈ W
      have hz := T.cut_down i D h z
      exact (show y = C.down h z from Subtype.ext
        (congrArg (fun p : Stage (T.stage (i+k)) => p.val) (he.trans hz.symm))) ▸ hy
  · intro z
    obtain ⟨j, hj, W, hW⟩ := T.repr z.val i
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hj
    have hz := z.property
    rw [Set.mem_Icc, hW, ← T.finiteSet_raise (Nat.le_add_right i k) U,
      ← T.finiteSet_raise (Nat.le_add_right i k) V, finiteSet_le, finiteSet_le] at hz
    obtain ⟨Z, hZ⟩ := fill_surj (T.cut_subset i D k) (T.cut_match i U V k) W hz.1 hz.2
    exact ⟨k, Z, Subtype.ext ((congrArg (T.finiteSet (i+k)) hZ).trans hW.symm)⟩

end Tower

theorem interval_iso (s : Set ℕ) (a b : (canonical s).L) (hab : a < b) :
    Nonempty ((canonical s).L ≃o Set.Icc a b) := by
  let T := canonical s
  obtain ⟨i, U, V, rfl, rfl⟩ := T.repr_two a b
  have hu := (T.finiteSet_le i U V).mp hab.le
  let D := lowerDifference U V
  let C := T.cut i D
  have hr : Rich s C := Tower.cut_rich (canonical_rich s)
  have hv : ∀ n, Valid s (C.stage n) := Tower.cut_valid (canonical_valid s)
  have hnot : ¬ V ≤ U := fun h => hab.not_ge ((T.finiteSet_le i _ _).mpr h)
  change ¬ (V : Set (Stage (T.stage i))) ⊆ (U : Set _) at hnot
  obtain ⟨x, hxV, hxU⟩ := Set.not_subset.mp hnot
  let x' : Stage (C.stage 0) := ⟨x.val, (T.mem_cut i D 0 x).mpr (by
    simp only [T.down_refl]
    exact (mem_difference U V x).mpr ⟨hxV, hxU⟩)⟩
  obtain ⟨j, ⟨f⟩⟩ := start hr x'
  let w : Bridge T C := ⟨0, j, f⟩
  exact ⟨(bridgeIso (advance (canonical_rich s) hr (canonical_valid s) hv) w).trans
    (T.intervalCut i U V hu)⟩

theorem adj_symm {n a b : ℕ} (h : Adj n a b) : Adj n b a := by
  unfold Adj at *
  tauto

def prev (n a : ℕ) := if a = 0 then size n - 1 else a - 1
def nextIndex (n a : ℕ) := if a + 1 = size n then 0 else a + 1

theorem neighbors {n a : ℕ} (ha : a < size n) :
    prev n a < size n ∧ nextIndex n a < size n ∧ prev n a ≠ nextIndex n a ∧
      Adj n a (prev n a) ∧ Adj n a (nextIndex n a) := by
  unfold prev nextIndex Adj
  split <;> split <;> unfold size at * <;> omega

theorem neighbors_only {n a b : ℕ} (ha : a < size n) (hb : b < size n) (h : Adj n a b) :
    b = prev n a ∨ b = nextIndex n a := by
  unfold prev nextIndex
  unfold Adj at h
  split <;> split <;> unfold size at * <;> omega

theorem adjacent_edges {n a b : ℕ} (h : Adj n a b) : Edge n a b ∨ Edge n b a := by
  have hs := adj_symm h
  have hp : (a % 2 = 0 ∧ b % 2 = 1) ∨ (b % 2 = 0 ∧ a % 2 = 1) := by
    unfold Adj size at h
    omega
  exact hp.imp (fun h' => ⟨h'.1, h'.2, h⟩) (fun h' => ⟨h'.1, h'.2, hs⟩)

theorem comparability_adj {x y : Vertex} (hne : x ≠ y) (hle : x ≤ y ∨ y ≤ x) :
    x.key = y.key ∧ Adj x.code x.index y.index := by
  obtain h | h := hle
  · obtain ⟨hk, h | h⟩ := (vertex_le x y).mp h
    · exact False.elim (hne (Vertex.ext (congrArg Prod.fst hk) (congrArg Prod.snd hk) h))
    · exact ⟨hk, h.2.2⟩
  · obtain ⟨hk, h | h⟩ := (vertex_le y x).mp h
    · exact False.elim (hne (Vertex.ext (congrArg Prod.fst hk).symm (congrArg Prod.snd hk).symm h.symm))
    · have he : y.code = x.code := congrArg Prod.snd hk
      exact ⟨hk.symm, he ▸ adj_symm h.2.2⟩

/-- An injective map preserving the oriented cycle edges into a valid stage
can only land in a whole cycle of the same size. -/
theorem stage_detect {s : Set ℕ} {P : Finset Vertex} (hv : Valid s P) (n : ℕ)
    (f : Fin (size n) → Stage P) (hi : Function.Injective f)
    (hf : ∀ a b, Edge n a.val b.val → f a ≤ f b) : n ∈ s := by
  let z : Fin (size n) := ⟨0, by unfold size; omega⟩
  let l := (f z).val.label
  let m := (f z).val.code
  have adjacent (a b : Fin (size n)) (h : Adj n a.val b.val) :
      (f a).val.key = (f b).val.key ∧ Adj (f a).val.code (f a).val.index (f b).val.index := by
    have hab : a ≠ b := by
      intro he
      subst b
      unfold Adj size at h
      omega
    apply comparability_adj (fun e => hab (hi (Subtype.ext e)))
    exact (adjacent_edges h).imp (hf a b) (hf b a)
  have key_const (a : Fin (size n)) : (f a).val.key = (l, m) := by
    obtain ⟨k, hk⟩ := a
    induction k with
    | zero => rfl
    | succ k ih =>
      have hk' : k < size n := by omega
      exact (adjacent ⟨k+1, hk⟩ ⟨k, hk'⟩ (Or.inr (Or.inl rfl))).1.trans (ih hk')
  have bound (a : Fin (size n)) : (f a).val.index < size m := by
    have he : (f a).val = Vertex.mk l m (f a).val.index :=
      Vertex.ext (congrArg Prod.fst (key_const a)) (congrArg Prod.snd (key_const a)) rfl
    exact Finset.mem_range.mp ((hv l m).1 (mem_indices.mpr (he ▸ (f a).property)))
  let g (a : Fin (size n)) : Fin (size m) := ⟨(f a).val.index, bound a⟩
  have hg : Function.Injective g := by
    intro a b h
    apply hi
    apply Subtype.ext
    have hk := (key_const a).trans (key_const b).symm
    exact Vertex.ext (congrArg Prod.fst hk) (congrArg Prod.snd hk) (congrArg Fin.val h)
  have gadj (a b : Fin (size n)) (h : Adj n a.val b.val) : Adj m (g a).val (g b).val := by
    have he : (f a).val.code = m := congrArg Prod.snd (key_const a)
    change Adj m (f a).val.index (f b).val.index
    simpa only [he] using (adjacent a b h).2
  have closed (a : Fin (size n)) (b : Fin (size m)) (h : Adj m (g a).val b.val) :
      b ∈ Set.range g := by
    obtain ⟨hv, hw, hne, hp, hn⟩ := neighbors a.isLt
    let v : Fin (size n) := ⟨prev n a.val, hv⟩
    let w : Fin (size n) := ⟨nextIndex n a.val, hw⟩
    have hd : (g v).val ≠ (g w).val := fun e => hne (congrArg Fin.val (hg (Fin.ext e)))
    have hh := neighbors_only (g a).isLt b.isLt h
    have hh₁ := neighbors_only (g a).isLt (g v).isLt (gadj a v hp)
    have hh₂ := neighbors_only (g a).isLt (g w).isLt (gadj a w hn)
    have he : b.val = (g v).val ∨ b.val = (g w).val := by
      rcases hh₁ with h₁ | h₁
      · have h₂ := hh₂.resolve_left (fun e => hd (h₁.trans e.symm))
        exact hh.imp (fun e => e.trans h₁.symm) (fun e => e.trans h₂.symm)
      · have h₂ := hh₂.resolve_right (fun e => hd (h₁.trans e.symm))
        exact hh.symm.imp (fun e => e.trans h₁.symm) (fun e => e.trans h₂.symm)
    exact he.elim (fun h => ⟨v, Fin.ext h.symm⟩) (fun h => ⟨w, Fin.ext h.symm⟩)
  have reachZero (k : ℕ) (hk : k < size m) (hr : (⟨k, hk⟩ : Fin (size m)) ∈ Set.range g) :
      (⟨0, by unfold size; omega⟩ : Fin (size m)) ∈ Set.range g := by
    induction k with
    | zero => exact hr
    | succ k ih =>
      obtain ⟨a, ha⟩ := hr
      have hk' : k < size m := by omega
      apply ih hk'
      apply closed a ⟨k, hk'⟩
      rw [ha]
      exact Or.inr (Or.inl rfl)
  have zero_mem := reachZero (g z).val (g z).isLt ⟨z, rfl⟩
  have hsurj : Function.Surjective g := by
    rintro ⟨k, hk⟩
    change (⟨k, hk⟩ : Fin (size m)) ∈ Set.range g
    induction k with
    | zero => exact zero_mem
    | succ k ih =>
      obtain ⟨a, ha⟩ := ih (by omega)
      apply closed a ⟨k+1, hk⟩
      rw [ha]
      exact Or.inl rfl
  have hs := Fintype.card_congr (Equiv.ofBijective g ⟨hg, hsurj⟩)
  simp only [Fintype.card_fin] at hs
  have hnm : m = n := by unfold size at hs; omega
  rw [← hnm]
  apply (hv l m).2
  intro k hk
  let b : Fin (size m) := ⟨k, Finset.mem_range.mp hk⟩
  obtain ⟨a, ha⟩ := hsurj b
  apply mem_indices.mpr
  have he : (f a).val = Vertex.mk l m k :=
    Vertex.ext (congrArg Prod.fst (key_const a)) (congrArg Prod.snd (key_const a)) (congrArg Fin.val ha)
  exact he ▸ (f a).property

/-- The order on two-valued bounded lattice homomorphisms detects the cycle edges.
The inequalities are reversed because vertices are evaluated on lower sets. -/
def HasCycle (α : Type) [Lattice α] [BoundedOrder α] (n : ℕ) : Prop :=
  ∃ f : Fin (size n) → BoundedLatticeHom α Bool, Function.Injective f ∧
    ∀ a b, Edge n a.val b.val → ∀ U, f b U ≤ f a U

theorem HasCycle.congr {α β : Type} [Lattice α] [BoundedOrder α]
    [Lattice β] [BoundedOrder β] {n : ℕ} (e : α ≃o β) (h : HasCycle α n) :
    HasCycle β n := by
  obtain ⟨f, hf, he⟩ := h
  let g : BoundedLatticeHom β α := {
    toFun := e.symm
    map_sup' := e.symm.map_sup
    map_inf' := e.symm.map_inf
    map_top' := e.symm.map_top
    map_bot' := e.symm.map_bot }
  refine ⟨fun a => (f a).comp g, ?_, fun a b h U => he a b h (e.symm U)⟩
  intro a b h
  apply hf
  ext U
  have H := DFunLike.congr_fun h (e U)
  change f a (e.symm (e U)) = f b (e.symm (e U)) at H
  simpa only [e.symm_apply_apply] using H

theorem bool_eq_bot_of_not_top (b : Bool) (h : b ≠ ⊤) : b = ⊥ := by
  cases b <;> first | rfl | exact False.elim (h rfl)

theorem finite_hom_eval {α : Type} [PartialOrder α] [Finite α]
    (h : BoundedLatticeHom (LowerSet α) Bool) :
    ∃ x : α, ∀ U, h U = ⊤ ↔ x ∈ U := by
  let : Fintype α := Fintype.ofFinite α
  let : Finite (LowerSet α) := Finite.of_injective
    (fun U : LowerSet α => (U : Set α)) SetLike.coe_injective
  let : Fintype (LowerSet α) := Fintype.ofFinite _
  let F : Finset (LowerSet α) := Finset.univ.filter fun U => h U = ⊤
  let M := F.inf id
  have hM : h M = ⊤ := by
    change h (F.inf id) = ⊤
    rw [map_finset_inf]
    exact le_antisymm le_top (Finset.le_inf fun U hU =>
      le_of_eq (Finset.mem_filter.mp hU).2.symm)
  have least (U : LowerSet α) (hU : h U = ⊤) : M ≤ U :=
    Finset.inf_le (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hU⟩)
  let S : Finset α := Finset.univ.filter fun x => x ∈ M
  have hs : S.sup LowerSet.Iic = M := by
    refine le_antisymm (Finset.sup_le ?_) ?_
    · intro x hx y hy
      exact M.lower hy (Finset.mem_filter.mp hx).2
    · intro x hx
      exact (Finset.le_sup (f := LowerSet.Iic) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩)
        : LowerSet.Iic x ≤ S.sup LowerSet.Iic) (show x ∈ LowerSet.Iic x from le_rfl)
  have hp : ∃ x ∈ S, h (LowerSet.Iic x) = ⊤ := by
    by_contra! hnone
    have H : h M ≤ ⊥ := by
      rw [← hs, map_finset_sup]
      exact Finset.sup_le (fun x hx => le_of_eq (bool_eq_bot_of_not_top _ (hnone x hx)))
    rw [hM] at H
    exact (by decide : ¬ (⊤ : Bool) ≤ ⊥) H
  obtain ⟨x, hx, ht⟩ := hp
  refine ⟨x, fun U => ⟨fun H => least U H (Finset.mem_filter.mp hx).2, ?_⟩⟩
  intro hU
  have hl : LowerSet.Iic x ≤ U := fun _ hy => U.lower hy hU
  exact le_antisymm le_top (ht ▸ (show h (LowerSet.Iic x) ≤ h U from OrderHomClass.monotone h hl))

namespace Tower

variable (T : Tower)

def indicator (p : Prop) : Bool := @decide p (Classical.propDecidable p)

def evalHom (x : T.Point) : BoundedLatticeHom T.L Bool where
  toFun U := indicator (x ∈ U.val)
  map_sup' U V := by
    change indicator (x ∈ U.val ∨ x ∈ V.val) = (indicator (x ∈ U.val) ⊔ indicator (x ∈ V.val))
    by_cases h : x ∈ U.val <;> by_cases g : x ∈ V.val <;> simp [indicator, h, g]
  map_inf' U V := by
    change indicator (x ∈ U.val ∧ x ∈ V.val) = (indicator (x ∈ U.val) ⊓ indicator (x ∈ V.val))
    by_cases h : x ∈ U.val <;> by_cases g : x ∈ V.val <;> simp [indicator, h, g]
  map_top' := by change indicator True = true; simp [indicator]
  map_bot' := by change indicator False = false; simp [indicator]

@[simp] theorem evalHom_stage (i : ℕ) (x : T.Point) (U : LowerSet (Stage (T.stage i))) :
    T.evalHom x (T.finiteSet i U) = ⊤ ↔ T.eval i x ∈ U := by
  change indicator (T.eval i x ∈ U) = true ↔ T.eval i x ∈ U
  simp [indicator]

theorem started_mono (i j : ℕ) {x y : Stage (T.stage i)} (hxy : x ≤ y) :
    T.eval j (T.started i x) ≤ T.eval j (T.started i y) := by
  change (if h : j ≤ i then T.down h x else (T.link (le_of_not_ge h)).up x) ≤
    (if h : j ≤ i then T.down h y else (T.link (le_of_not_ge h)).up y)
  by_cases h : j ≤ i
  · rw [dif_pos h, dif_pos h]
    exact (T.link h).mono hxy
  · rw [dif_neg h, dif_neg h]
    exact ((T.link (le_of_not_ge h)).up_le x y).mpr hxy

theorem hasCycle_of_stage (n i : ℕ) (f : Fin (size n) → Stage (T.stage i))
    (hf : Function.Injective f) (he : ∀ a b, Edge n a.val b.val → f a ≤ f b) :
    HasCycle T.L n := by
  refine ⟨fun a => T.evalHom (T.started i (f a)), ?_, ?_⟩
  · intro a b h
    apply hf
    apply le_antisymm
    · have h' := DFunLike.congr_fun h (T.finiteSet i (LowerSet.Iic (f b)))
      have ht : T.evalHom (T.started i (f b)) (T.finiteSet i (LowerSet.Iic (f b))) = ⊤ :=
        (T.evalHom_stage _ _ _).mpr (by rw [eval_started, LowerSet.mem_Iic_iff])
      have := (T.evalHom_stage _ _ _).mp (h'.trans ht)
      rwa [eval_started] at this
    · have h' := DFunLike.congr_fun h.symm (T.finiteSet i (LowerSet.Iic (f a)))
      have ht : T.evalHom (T.started i (f a)) (T.finiteSet i (LowerSet.Iic (f a))) = ⊤ :=
        (T.evalHom_stage _ _ _).mpr (by rw [eval_started, LowerSet.mem_Iic_iff])
      have := (T.evalHom_stage _ _ _).mp (h'.trans ht)
      rwa [eval_started] at this
  · intro a b h U
    obtain ⟨i', V, hV⟩ := U.property
    have hU : U = T.finiteSet i' V := Subtype.ext hV
    rw [hU]
    by_cases hb : T.evalHom (T.started i (f b)) (T.finiteSet i' V) = ⊤
    · have hv := (T.evalHom_stage _ _ _).mp hb
      have ha := (T.evalHom_stage _ _ _).mpr (V.lower (T.started_mono i i' (he a b h)) hv)
      rw [ha]
      exact le_top
    · rw [bool_eq_bot_of_not_top _ hb]
      exact bot_le

theorem detect {s : Set ℕ} (hv : ∀ i, Valid s (T.stage i)) (n : ℕ)
    (h : HasCycle T.L n) : n ∈ s := by
  obtain ⟨f, hf, he⟩ := h
  have observation (a b : Fin (size n)) : ∃ i, a ≠ b →
      ∃ U : LowerSet (Stage (T.stage i)), f a (T.finiteSet i U) ≠ f b (T.finiteSet i U) := by
    by_cases hab : a = b
    · exact ⟨0, fun h => False.elim (h hab)⟩
    · have h' : ∃ U, f a U ≠ f b U := by
        by_contra! hn
        exact hab (hf (BoundedLatticeHom.ext hn))
      obtain ⟨U, hU⟩ := h'
      obtain ⟨i, V, hV⟩ := U.property
      exact ⟨i, fun _ => ⟨V, (show U = T.finiteSet i V from Subtype.ext hV) ▸ hU⟩⟩
  choose i hi using observation
  let N := (Finset.univ : Finset (Fin (size n) × Fin (size n))).sup (fun ab => i ab.1 ab.2)
  have L (a b : Fin (size n)) : i a b ≤ N :=
    Finset.le_sup (f := fun ab => i ab.1 ab.2) (Finset.mem_univ (a,b))
  have ev (a : Fin (size n)) : ∃ x : Stage (T.stage N),
      ∀ U, f a (T.finiteSet N U) = ⊤ ↔ x ∈ U := finite_hom_eval ((f a).comp (T.stageHom N))
  choose g hg using ev
  apply stage_detect (hv N) n g
  · intro a b h
    by_contra! hab
    obtain ⟨U, hU⟩ := hi a b hab
    let V := T.raise (L a b) U
    have hV : f a (T.finiteSet N V) ≠ f b (T.finiteSet N V) := by
      dsimp only [V]
      rwa [T.finiteSet_raise]
    apply hV
    by_cases ha : f a (T.finiteSet N V) = ⊤
    · exact ha.trans ((hg b V).mpr (h ▸ (hg a V).mp ha)).symm
    · have hb : f b (T.finiteSet N V) ≠ ⊤ := fun e => ha ((hg a V).mpr (h.symm ▸ (hg b V).mp e))
      exact (bool_eq_bot_of_not_top _ ha).trans (bool_eq_bot_of_not_top _ hb).symm
  · intro a b h
    let U := LowerSet.Iic (g b)
    have hbt : f b (T.finiteSet N U) = ⊤ := (hg b U).mpr (LowerSet.mem_Iic_iff.mpr le_rfl)
    have hle := he a b h (T.finiteSet N U)
    rw [hbt] at hle
    exact (hg a U).mp (le_antisymm le_top hle)

end Tower

theorem canonical_hasCycle (s : Set ℕ) (n : ℕ) : HasCycle (canonical s).L n ↔ n ∈ s := by
  let T := canonical s
  refine ⟨T.detect (canonical_valid s) n, fun hn => ?_⟩
  let r : Request := ⟨root.val, n, Finset.range (size n), 0⟩
  obtain ⟨j, _, lab, _, hr⟩ := canonical_rich s 0 {r} (by
    intro t ht
    rw [Finset.mem_singleton.mp ht]
    exact ⟨root.property, Finset.Subset.rfl, fun _ => hn⟩)
  let f (a : Fin (size n)) : Stage (T.stage j) :=
    ⟨⟨lab r, n, a.val⟩, ((hr r (Finset.mem_singleton_self r) _).1.mpr
      (mem_block.mpr ⟨rfl, Finset.mem_range.mpr a.isLt⟩)).1⟩
  exact T.hasCycle_of_stage n j f (fun a b e =>
    Fin.ext (congrArg (fun x : Stage (T.stage j) => x.val.index) e))
    (fun a b h => show (f a).val ≤ (f b).val from ⟨rfl, Or.inr h⟩)

theorem canonical_injective {s t : Set ℕ} (e : (canonical s).L ≃o (canonical t).L) : s = t := by
  ext n
  exact ⟨fun h => (canonical_hasCycle t n).mp (((canonical_hasCycle s n).mpr h).congr e),
    fun h => (canonical_hasCycle s n).mp (((canonical_hasCycle t n).mpr h).congr e.symm)⟩

instance canonical_infinite (s : Set ℕ) : Infinite (canonical s).L := by
  let T := canonical s
  apply not_finite_iff_infinite.mp
  intro hF
  let : Fintype T.L := Fintype.ofFinite _
  let k := Fintype.card T.L + 1
  let req (i : Fin k) : Request := ⟨root.val, 0, {0}, i.val⟩
  obtain ⟨j, _, lab, hlab, hr⟩ := canonical_rich s 0 (Finset.univ.image req) (by
    intro r hr
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hr
    exact ⟨root.property, allowed_singleton s⟩)
  let v (i : Fin k) : Stage (T.stage j) :=
    ⟨⟨lab (req i), 0, 0⟩, ((hr (req i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩) _).1.mpr
      (mem_block.mpr ⟨rfl, Finset.mem_singleton_self 0⟩)).1⟩
  let f (i : Fin k) := T.finiteSet j (LowerSet.Iic (v i))
  have hf : Function.Injective f := by
    intro a b h
    have hp : v a = v b := by
      apply le_antisymm
      · exact (T.finiteSet_le _ _ _).mp h.le (LowerSet.mem_Iic_iff.mpr (le_refl (v a)))
      · exact (T.finiteSet_le _ _ _).mp h.ge (LowerSet.mem_Iic_iff.mpr (le_refl (v b)))
    exact Fin.ext (congrArg Request.id (hlab (congrArg (fun x : Stage (T.stage j) => x.val.label) hp)))
  have hh := Fintype.card_le_of_injective f hf
  rw [Fintype.card_fin] at hh
  exact (Nat.not_succ_le_self _) hh

end

end OMA.IntervalLattices

open OMA.IntervalLattices in
theorem OMA.solution : type_of% @OMA.S_mo_339700.main := by
  classical
  let e (s : Set ℕ) : ℕ ≃ (canonical s).L := Classical.choice inferInstance
  let F (s : Set ℕ) : Lattice ℕ := (e s).lattice
  let E (s : Set ℕ) : @OrderIso ℕ (canonical s).L (F s).toLE inferInstance :=
    { e s with map_rel_iff' := Iff.rfl }
  refine ⟨F, ?_, ?_⟩
  · intro s a b hab
    have hlt : (E s) a < (E s) b :=
      (@OrderIso.lt_iff_lt ℕ (canonical s).L (F s).toPreorder inferInstance (E s) a b).mpr hab
    obtain ⟨u⟩ := interval_iso s ((E s) a) ((E s) b) hlt
    let X : Set ℕ := @Set.Icc ℕ (F s).toPreorder a b
    let Y : Set (canonical s).L := Set.Icc ((E s) a) ((E s) b)
    let xLE : LE X := @Subtype.instLE ℕ (F s).toLE X
    let yLE : LE Y := inferInstance
    let q := @OrderIso.Icc ℕ (canonical s).L (F s) inferInstance (E s) a b
    exact ⟨@OrderIso.trans ℕ (canonical s).L X (F s).toLE inferInstance xLE (E s)
      (@OrderIso.trans (canonical s).L Y X inferInstance yLE xLE u
        (@OrderIso.symm X Y xLE yLE q))⟩
  · intro s t hst
    refine ⟨fun h => hst (canonical_injective ?_)⟩
    exact @OrderIso.trans (canonical s).L ℕ (canonical t).L inferInstance (F s).toLE
      inferInstance (@OrderIso.symm ℕ (canonical s).L (F s).toLE inferInstance (E s))
      (@OrderIso.trans ℕ ℕ (canonical t).L (F s).toLE (F t).toLE inferInstance h (E t))
