import OMAStatements.S_mo_188003
import Mathlib

open CategoryTheory Simplicial Opposite

namespace OMA.Aux188003

/-- jump pattern of a map into Fin 3 -/
def pat {n : ℕ} (f : Fin (n+1) → Fin 3) : Fin n → Bool :=
  fun i => decide (f i.castSucc < f i.succ)

def isD {n : ℕ} (p : Fin n → Bool) : Prop :=
  ∃ f : Fin (n+1) → Fin 3, (∀ i : Fin n, f i.castSucc ≤ f i.succ) ∧ pat f = p

instance {n : ℕ} (p : Fin n → Bool) : Decidable (isD p) := by
  unfold isD; infer_instance

def pmap {m n : ℕ} (θ : Fin (m+1) → Fin (n+1)) (p : Fin n → Bool) : Fin m → Bool :=
  fun i => decide (∃ k : Fin n, θ i.castSucc ≤ k.castSucc ∧ k.succ ≤ θ i.succ ∧ p k = true)

lemma jump_iff {n : ℕ} (f : Fin (n+1) → Fin 3) (hf : Monotone f) (a b : Fin (n+1))
    (hab : a ≤ b) :
    (∃ k : Fin n, a ≤ k.castSucc ∧ k.succ ≤ b ∧ f k.castSucc < f k.succ) ↔ f a < f b := by
  constructor
  · rintro ⟨k, h1, h2, h3⟩
    exact lt_of_le_of_lt (hf h1) (lt_of_lt_of_le h3 (hf h2))
  · revert hab
    induction b using Fin.induction with
    | zero =>
      intro hab hlt
      have : a = 0 := le_antisymm hab (Fin.zero_le _)
      subst this; exact absurd hlt (lt_irrefl _)
    | succ i ih =>
      intro hab hlt
      by_cases hai : a ≤ i.castSucc
      · by_cases h : f a < f i.castSucc
        · obtain ⟨k, h1, h2, h3⟩ := ih hai h
          exact ⟨k, h1, h2.trans (Fin.castSucc_le_succ i), h3⟩
        · have he : f a = f i.castSucc := le_antisymm (hf hai) (not_lt.1 h)
          exact ⟨i, hai, le_rfl, he ▸ hlt⟩
      · have : a = i.succ := by
          apply le_antisymm hab
          rw [not_le] at hai
          exact Fin.castSucc_lt_iff_succ_le.1 hai
        subst this; exact absurd hlt (lt_irrefl _)

lemma mono_of {n : ℕ} {f : Fin (n+1) → Fin 3} (hf : ∀ i : Fin n, f i.castSucc ≤ f i.succ) :
    Monotone f := Fin.monotone_iff_le_succ.2 hf

lemma pmap_pat {m n : ℕ} (θ : Fin (m+1) → Fin (n+1)) (hθ : Monotone θ)
    (f : Fin (n+1) → Fin 3) (hf : Monotone f) :
    pmap θ (pat f) = pat (f ∘ θ) := by
  funext i
  simp only [pmap, pat, Function.comp]
  have := jump_iff f hf (θ i.castSucc) (θ i.succ) (hθ (Fin.castSucc_le_succ i))
  simp only [decide_eq_true_eq]
  exact decide_eq_decide.2 this

lemma isD_pmap {m n : ℕ} (θ : Fin (m+1) → Fin (n+1)) (hθ : Monotone θ)
    (p : Fin n → Bool) (hp : isD p) : isD (pmap θ p) := by
  obtain ⟨f, hf, rfl⟩ := hp
  refine ⟨f ∘ θ, fun i => (mono_of hf) (hθ (Fin.castSucc_le_succ i)), ?_⟩
  rw [pmap_pat θ hθ f (mono_of hf)]

lemma pmap_id {n : ℕ} (p : Fin n → Bool) (hp : isD p) : pmap id p = p := by
  obtain ⟨f, hf, rfl⟩ := hp
  rw [pmap_pat id monotone_id f (mono_of hf)]; rfl

lemma pmap_comp {l m n : ℕ} (θ : Fin (m+1) → Fin (n+1)) (hθ : Monotone θ)
    (θ' : Fin (l+1) → Fin (m+1)) (hθ' : Monotone θ')
    (p : Fin n → Bool) (hp : isD p) : pmap (θ ∘ θ') p = pmap θ' (pmap θ p) := by
  obtain ⟨f, hf, rfl⟩ := hp
  rw [pmap_pat θ hθ f (mono_of hf), pmap_pat _ (hθ.comp hθ') f (mono_of hf),
    pmap_pat θ' hθ' _ ((mono_of hf).comp hθ)]
  rfl

abbrev Dob (n : ℕ) := {p : Fin n → Bool // isD p}
abbrev Yob (n : ℕ) := {y : Fin (n+1) → Fin 2 // ∀ i : Fin n, y i.castSucc ≤ y i.succ}
abbrev Zob (n : ℕ) := Dob n × Yob n

def dmap {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Dob n) : Dob m :=
  ⟨pmap θ.toOrderHom x.1, isD_pmap _ θ.toOrderHom.monotone _ x.2⟩

def ymap {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (y : Yob n) : Yob m :=
  ⟨y.1 ∘ θ.toOrderHom, fun i =>
    (Fin.monotone_iff_le_succ.2 y.2) (θ.toOrderHom.monotone (Fin.castSucc_le_succ i))⟩

universe u

def D : SSet.{u} where
  obj Δ := ULift.{u} (Dob Δ.unop.len)
  map θ := ↾fun x => ⟨dmap θ.unop x.down⟩
  map_id Δ := by
    ext x
    exact congrFun (pmap_id x.down.1 x.down.2) _
  map_comp θ θ' := by
    ext x
    exact congrFun (pmap_comp θ.unop.toOrderHom θ.unop.toOrderHom.monotone
      θ'.unop.toOrderHom θ'.unop.toOrderHom.monotone x.down.1 x.down.2) _

def Z : SSet.{u} where
  obj Δ := ULift.{u} (Zob Δ.unop.len)
  map θ := ↾fun x => ⟨(dmap θ.unop x.down.1, ymap θ.unop x.down.2)⟩
  map_id Δ := by
    ext x
    · exact congrFun (pmap_id x.down.1.1 x.down.1.2) _
    · rfl
  map_comp θ θ' := by
    ext x
    · exact congrFun (pmap_comp θ.unop.toOrderHom θ.unop.toOrderHom.monotone
        θ'.unop.toOrderHom θ'.unop.toOrderHom.monotone x.down.1.1 x.down.1.2) _
    · rfl

instance (Δ : SimplexCategoryᵒᵖ) : DecidableEq (Z.{u}.obj Δ) :=
  inferInstanceAs (DecidableEq (ULift (Zob _)))

instance (Δ : SimplexCategoryᵒᵖ) : DecidableEq (D.{u}.obj Δ) :=
  inferInstanceAs (DecidableEq (ULift (Dob _)))

lemma Z_map_down {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : Z.{u} _⦋n⦌) :
    (Z.map θ.op x).down = (dmap θ x.down.1, ymap θ x.down.2) := rfl

lemma succAbove_predAbove {k : ℕ} (j : Fin (k+1)) (i : Fin (k+2)) :
    j.succ.succAbove (j.predAbove i) = i ∨
      (i = j.succ ∧ j.succ.succAbove (j.predAbove i) = j.castSucc) := by
  by_cases h : i ≤ j.castSucc
  · left
    rw [Fin.predAbove_of_le_castSucc _ _ h, Fin.succAbove_of_castSucc_lt]
    · simp
    · rw [Fin.lt_def]; simp [Fin.le_def] at h ⊢; omega
  · rw [not_le] at h
    rw [Fin.predAbove_of_castSucc_lt _ _ h]
    by_cases h2 : i = j.succ
    · right
      subst h2
      refine ⟨rfl, ?_⟩
      rw [Fin.succAbove_of_castSucc_lt]
      · ext; simp
      · rw [Fin.lt_def]; simp
    · left
      rw [Fin.succAbove_of_le_castSucc]
      · simp
      · have : j.succ < i := by
          rw [Fin.lt_def] at h ⊢; rw [Fin.ext_iff] at h2; simp at h h2 ⊢; omega
        rw [Fin.le_def]; rw [Fin.lt_def] at this; simp at this ⊢; omega

/-- characterisation of nondegenerate simplices of Z -/
def ndc {n : ℕ} (x : Zob n) : Prop :=
  ∀ j : Fin n, x.1.1 j = true ∨ x.2.1 j.castSucc ≠ x.2.1 j.succ

instance {n : ℕ} (x : Zob n) : Decidable (ndc x) := by unfold ndc; infer_instance

lemma degen_of_not_ndc {k : ℕ} (x : Z.{u} _⦋k+1⦌) (h : ¬ ndc x.down) :
    x ∈ Z.degenerate (k+1) := by
  rw [SSet.degenerate_eq_iUnion_range_σ, Set.mem_iUnion]
  simp only [ndc, not_forall, not_or, Bool.not_eq_true, ne_eq, not_not] at h
  obtain ⟨j, hp, hy⟩ := h
  refine ⟨j, Z.δ j.succ x, ?_⟩
  obtain ⟨⟨⟨p, f, hf, rfl⟩, ⟨y, hy'⟩⟩⟩ := x
  have hfm := mono_of hf
  have key : ∀ i, f (j.succ.succAbove (j.predAbove i)) = f i ∧
      y (j.succ.succAbove (j.predAbove i)) = y i := by
    intro i
    rcases succAbove_predAbove j i with h1 | ⟨rfl, h1⟩
    · rw [h1]; exact ⟨rfl, rfl⟩
    · rw [h1]
      refine ⟨?_, hy⟩
      simp only [pat, decide_eq_false_iff_not, not_lt] at hp
      exact le_antisymm (hfm (Fin.castSucc_le_succ j)) hp
  apply ULift.ext
  change (dmap (SimplexCategory.σ j) (dmap (SimplexCategory.δ j.succ) _),
    ymap (SimplexCategory.σ j) (ymap (SimplexCategory.δ j.succ) _)) = _
  ext i
  · simp only [dmap]
    rw [pmap_pat _ (SimplexCategory.δ j.succ).toOrderHom.monotone f hfm,
      pmap_pat _ (SimplexCategory.σ j).toOrderHom.monotone _
        (hfm.comp (SimplexCategory.δ j.succ).toOrderHom.monotone)]
    simp only [pat, Function.comp]
    exact congrArg₂ (fun a b => decide (a < b)) (key i.castSucc).1 (key i.succ).1
  · exact congrArg Fin.val (key i).2

lemma nd_of_ndc {n : ℕ} (x : Z.{u} _⦋n⦌) (h : ndc x.down) : x ∈ Z.nonDegenerate n := by
  cases n with
  | zero => simp
  | succ k =>
    rw [SSet.mem_nonDegenerate_iff_notMem_degenerate, SSet.degenerate_eq_iUnion_range_σ,
      Set.mem_iUnion]
    rintro ⟨i, w, rfl⟩
    rcases h i with h1 | h1
    · change pmap (SimplexCategory.σ i).toOrderHom w.down.1.1 i = true at h1
      simp only [pmap, decide_eq_true_eq] at h1
      obtain ⟨m, h2, h3, -⟩ := h1
      change i.predAbove i.castSucc ≤ m.castSucc at h2
      change m.succ ≤ i.predAbove i.succ at h3
      rw [Fin.predAbove_castSucc_self] at h2
      rw [Fin.predAbove_succ_self] at h3
      rw [Fin.le_def] at h2 h3; simp at h2 h3; omega
    · apply h1
      change w.down.2.1 (i.predAbove i.castSucc) = w.down.2.1 (i.predAbove i.succ)
      rw [Fin.predAbove_castSucc_self, Fin.predAbove_succ_self]

lemma ndc_of_nd {n : ℕ} (x : Z.{u} _⦋n⦌) (h : x ∈ Z.nonDegenerate n) : ndc x.down := by
  cases n with
  | zero => intro j; exact j.elim0
  | succ k =>
    by_contra h'
    exact h (degen_of_not_ndc x h')

lemma dim_le_of_ndc {n : ℕ} (x : Zob n) (h : ndc x) : n ≤ 3 := by
  obtain ⟨⟨p, f, hf, rfl⟩, ⟨y, hy⟩⟩ := x
  let g : Fin (n+1) → Fin 4 := fun i => ⟨(f i).val + (y i).val, by omega⟩
  have hg : StrictMono g := by
    rw [Fin.strictMono_iff_lt_succ]
    intro i
    have h1 := hf i
    have h2 := hy i
    rcases h i with h3 | h3
    · simp only [pat, decide_eq_true_eq] at h3
      rw [Fin.lt_def]; simp only [g]
      rw [Fin.lt_def] at h3; rw [Fin.le_def] at h1 h2; omega
    · rw [Fin.lt_def]; simp only [g]
      have : (y i.castSucc).val ≠ (y i.succ).val := fun e => h3 (Fin.ext e)
      rw [Fin.le_def] at h1 h2; omega
  have := Fintype.card_le_of_injective g hg.injective
  simp at this; omega

def baseZ (n : ℕ) : Zob n :=
  (⟨fun _ => false, ⟨fun _ => 0, fun _ => le_rfl, by funext i; simp [pat]⟩⟩,
   ⟨fun _ => 1, fun _ => le_rfl⟩)

def A : Z.{u}.Subcomplex where
  obj Δ := {x | x.down = baseZ _}
  map θ := by
    rintro ⟨x⟩ (hx : x = _)
    subst hx
    change (dmap θ.unop _, ymap θ.unop _) = baseZ _
    ext i
    · simp only [dmap, pmap, baseZ]
      simp
    · rfl

def mkZ {n : ℕ} (p : Fin n → Bool) (y : Fin (n+1) → Fin 2) (hp : isD p)
    (hy : ∀ i : Fin n, y i.castSucc ≤ y i.succ) : Z.{u} _⦋n⦌ :=
  ⟨(⟨p, hp⟩, ⟨y, hy⟩)⟩

inductive Idx where
  | c0 | c1 | c2 | c3 | c4 | c5 | c6
  deriving DecidableEq

open Idx

def dimF (s : Idx) : ℕ := match s with
  | .c0 => (0 : _)
  | .c1 => (1 : _)
  | .c2 => (1 : _)
  | .c3 => (1 : _)
  | .c4 => (2 : _)
  | .c5 => (2 : _)
  | .c6 => (2 : _)

def simp1 (s : Idx) : Z.{u} _⦋dimF s + 1⦌ := match s with
  | .c0 => mkZ ![true] ![0, 1] (by decide) (by decide)
  | .c1 => mkZ ![false, true] ![0, 1, 1] (by decide) (by decide)
  | .c2 => mkZ ![true, false] ![0, 0, 1] (by decide) (by decide)
  | .c3 => mkZ ![true, true] ![0, 1, 1] (by decide) (by decide)
  | .c4 => mkZ ![true, true, false] ![0, 0, 0, 1] (by decide) (by decide)
  | .c5 => mkZ ![true, false, true] ![0, 0, 1, 1] (by decide) (by decide)
  | .c6 => mkZ ![false, true, true] ![0, 1, 1, 1] (by decide) (by decide)

def idxF (s : Idx) : Fin (dimF s + 2) := match s with
  | .c0 => (1 : _)
  | .c1 => (2 : _)
  | .c2 => (2 : _)
  | .c3 => (0 : _)
  | .c4 => (3 : _)
  | .c5 => (2 : _)
  | .c6 => (0 : _)

instance (n : ℕ) : Fintype (Dob n) := Subtype.fintype _
instance (n : ℕ) : Fintype (Yob n) := Subtype.fintype _
instance (n : ℕ) : Fintype (Zob n) := instFintypeProd _ _

lemma ndc_simp1 (s : Idx) : ndc (simp1.{u} s).down := by cases s <;> decide
lemma ndc_simp2 (s : Idx) : ndc (Z.{u}.δ (idxF s) (simp1 s)).down := by cases s <;> decide
lemma nb_simp1 (s : Idx) : (simp1.{u} s).down ≠ baseZ _ := by cases s <;> decide
lemma nb_simp2 (s : Idx) : (Z.{u}.δ (idxF s) (simp1 s)).down ≠ baseZ _ := by cases s <;> decide

def eI0 : Zob 1 := (simp1.{0} .c0).down
def eII0 : Zob 0 := (Z.{0}.δ (idxF .c0) (simp1.{0} .c0)).down
def eI1 : Zob 2 := (simp1.{0} .c1).down
def eII1 : Zob 1 := (Z.{0}.δ (idxF .c1) (simp1.{0} .c1)).down
def eI2 : Zob 2 := (simp1.{0} .c2).down
def eII2 : Zob 1 := (Z.{0}.δ (idxF .c2) (simp1.{0} .c2)).down
def eI3 : Zob 2 := (simp1.{0} .c3).down
def eII3 : Zob 1 := (Z.{0}.δ (idxF .c3) (simp1.{0} .c3)).down
def eI4 : Zob 3 := (simp1.{0} .c4).down
def eII4 : Zob 2 := (Z.{0}.δ (idxF .c4) (simp1.{0} .c4)).down
def eI5 : Zob 3 := (simp1.{0} .c5).down
def eII5 : Zob 2 := (Z.{0}.δ (idxF .c5) (simp1.{0} .c5)).down
def eI6 : Zob 3 := (simp1.{0} .c6).down
def eII6 : Zob 2 := (Z.{0}.δ (idxF .c6) (simp1.{0} .c6)).down

lemma eI_eq (s : Idx) : (simp1.{u} s).down = (simp1.{0} s).down := by cases s <;> rfl
lemma eII_eq (s : Idx) : (Z.{u}.δ (idxF s) (simp1.{u} s)).down =
    (Z.{0}.δ (idxF s) (simp1.{0} s)).down := by cases s <;> rfl

lemma enum0 (x : Zob 0) (h : ndc x) (hb : x ≠ baseZ 0) : x = eII0 := by
  revert x; decide

lemma enum1 (x : Zob 1) (h : ndc x) (hb : x ≠ baseZ 1) :
    x ∈ [eI0, eII1, eII2, eII3] := by
  revert x; decide

lemma enum2 (x : Zob 2) (h : ndc x) (hb : x ≠ baseZ 2) :
    x ∈ [eI1, eI2, eI3, eII4, eII5, eII6] := by
  revert x; decide

lemma enum3 (x : Zob 3) (h : ndc x) (hb : x ≠ baseZ 3) :
    x = eI4 ∨ x = eI5 ∨ x = eI6 := by
  revert x; decide

lemma mk_eq_of_down {m n : ℕ} (h : m = n) (x : Z.{u} _⦋m⦌) (y : Z.{u} _⦋n⦌)
    (hxy : HEq x.down y.down) : SSet.S.mk x = SSet.S.mk y := by
  subst h
  have : x = y := ULift.ext _ _ (eq_of_heq hxy)
  rw [this]

lemma ne_of_down {n : ℕ} (x y : Z.{u} _⦋n⦌) (h : ¬ @Eq (Zob n) x.down y.down) :
    SSet.S.mk x ≠ SSet.S.mk y := by
  intro e
  rw [SSet.S.ext_iff] at e
  exact h (congrArg ULift.down e)

lemma ne_of_dim {m n : ℕ} (h : m ≠ n) (x : Z.{u} _⦋m⦌) (y : Z.{u} _⦋n⦌) :
    SSet.S.mk x ≠ SSet.S.mk y := fun e => h (SSet.S.dim_eq_of_mk_eq e)

def core : A.{u}.PairingCore where
  ι := Idx
  dim := dimF
  simplex := simp1
  index := idxF
  nonDegenerate₁ s := nd_of_ndc _ (ndc_simp1 s)
  nonDegenerate₂ s := nd_of_ndc _ (ndc_simp2 s)
  notMem₁ s := nb_simp1 s
  notMem₂ s := nb_simp2 s
  injective_type₁' {s t} h := by
    cases s <;> cases t <;> first
      | rfl
      | exact absurd h (ne_of_dim (by decide) _ _)
      | exact absurd h (ne_of_down _ _ (by decide))
  injective_type₂' {s t} h := by
    cases s <;> cases t <;> first
      | rfl
      | exact absurd h (ne_of_dim (by decide) _ _)
      | exact absurd h (ne_of_down _ _ (by decide))
  type₁_ne_type₂' s t := by
    cases s <;> cases t <;> first
      | exact ne_of_dim (by decide) _ _
      | exact ne_of_down _ _ (by decide)
  surjective' x := by
    obtain ⟨n, x, hx, hx', rfl⟩ := SSet.Subcomplex.N.mk_surjective x
    have h1 := ndc_of_nd x hx
    have h2 : x.down ≠ baseZ n := hx'
    have h3 := dim_le_of_ndc _ h1
    change ∃ s, SSet.S.mk x = _ ∨ SSet.S.mk x = _
    interval_cases n
    · have := enum0 _ h1 h2
      exact ⟨.c0, Or.inr (mk_eq_of_down rfl _ _ (heq_of_eq (this.trans (eII_eq.{u} .c0).symm)))⟩
    · have := enum1 _ h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h | h | h
      · exact ⟨.c0, Or.inl (mk_eq_of_down rfl _ _ (heq_of_eq (h.trans (eI_eq.{u} .c0).symm)))⟩
      · exact ⟨.c1, Or.inr (mk_eq_of_down rfl _ _ (heq_of_eq (h.trans (eII_eq.{u} .c1).symm)))⟩
      · exact ⟨.c2, Or.inr (mk_eq_of_down rfl _ _ (heq_of_eq (h.trans (eII_eq.{u} .c2).symm)))⟩
      · exact ⟨.c3, Or.inr (mk_eq_of_down rfl _ _ (heq_of_eq (h.trans (eII_eq.{u} .c3).symm)))⟩
    · have := enum2 _ h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h | h | h | h | h
      · exact ⟨.c1, Or.inl (mk_eq_of_down rfl _ _ (heq_of_eq (h.trans (eI_eq.{u} .c1).symm)))⟩
      · exact ⟨.c2, Or.inl (mk_eq_of_down rfl _ _ (heq_of_eq (h.trans (eI_eq.{u} .c2).symm)))⟩
      · exact ⟨.c3, Or.inl (mk_eq_of_down rfl _ _ (heq_of_eq (h.trans (eI_eq.{u} .c3).symm)))⟩
      · exact ⟨.c4, Or.inr (mk_eq_of_down rfl _ _ (heq_of_eq (h.trans (eII_eq.{u} .c4).symm)))⟩
      · exact ⟨.c5, Or.inr (mk_eq_of_down rfl _ _ (heq_of_eq (h.trans (eII_eq.{u} .c5).symm)))⟩
      · exact ⟨.c6, Or.inr (mk_eq_of_down rfl _ _ (heq_of_eq (h.trans (eII_eq.{u} .c6).symm)))⟩
    · have := enum3 _ h1 h2
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      rcases this with h | h | h
      · exact ⟨.c4, Or.inl (mk_eq_of_down rfl _ _ (heq_of_eq (h.trans (eI_eq.{u} .c4).symm)))⟩
      · exact ⟨.c5, Or.inl (mk_eq_of_down rfl _ _ (heq_of_eq (h.trans (eI_eq.{u} .c5).symm)))⟩
      · exact ⟨.c6, Or.inl (mk_eq_of_down rfl _ _ (heq_of_eq (h.trans (eI_eq.{u} .c6).symm)))⟩

instance core_proper : core.{u}.IsProper where
  isUniquelyCodimOneFace s := by
    refine (SSet.S.IsUniquelyCodimOneFace.iff (X := Z.{u})
      (Z.δ (idxF s) (simp1 s)) (simp1 s)).2 ⟨idxF s, rfl, ?_⟩
    revert s
    intro s
    cases s <;> decide

def rk (s : Idx) : ℕ := match s with
  | .c0 => 0
  | .c1 => 2
  | .c2 => 3
  | .c3 => 1
  | .c4 => 5
  | .c5 => 4
  | .c6 => 6

lemma no_map {a b : ℕ} (x : Z.{u} _⦋b⦌) (y : Z.{u} _⦋a⦌)
    (H : ∀ g : Fin (a+1) → Fin (b+1),
      ¬ (@Eq (Fin a → Bool) (pmap g x.down.1.1) y.down.1.1 ∧
         @Eq (Fin (a+1) → Fin 2) (x.down.2.1 ∘ g) y.down.2.1))
    (f : ⦋a⦌ ⟶ ⦋b⦌) : Z.map f.op x ≠ y := by
  intro e
  apply H f.toOrderHom
  subst e
  exact ⟨rfl, rfl⟩

lemma exists_map_of_lt {s t : Idx} (h : core.{u}.type₂ s < core.{u}.type₁ t) :
    ∃ f : ⦋dimF s⦌ ⟶ ⦋dimF t + 1⦌, Z.{u}.map f.op (simp1.{u} t) = Z.{u}.δ (idxF s) (simp1.{u} s) :=
  SSet.S.le_iff.1 h.le

lemma anc (s t : Idx) (h : core.{u}.AncestralRel s t) : rk s < rk t := by
  obtain ⟨hne, hlt⟩ := h
  obtain ⟨f, hf⟩ := exists_map_of_lt hlt
  cases s <;> cases t <;> first
    | decide
    | exact absurd rfl hne
    | exact absurd hf (no_map.{u} _ _ (by decide) f)

instance core_regular : core.{u}.IsRegular where
  wf := Subrelation.wf (fun {s t} h => anc s t h) (measure rk).wf

theorem anodyne_A : SSet.anodyneExtensions A.{u}.ι :=
  core.{u}.pairing.anodyneExtensions

def incl1 : D.{u} ⟶ Z.{u} where
  app _ := ↾fun x => ⟨(x.down, ⟨fun _ => 1, fun _ => le_rfl⟩)⟩
  naturality _ _ _ := rfl

def proj : Z.{u} ⟶ D.{u} where
  app _ := ↾fun x => ⟨x.down.1⟩
  naturality _ _ _ := rfl

/-- the counterexample map -/
def fmap : A.{u}.toSSet ⟶ D.{u} := A.ι ≫ proj

lemma incl1_proj : incl1.{u} ≫ proj = 𝟙 _ := rfl

lemma fmap_incl1 : fmap.{u} ≫ incl1 = A.ι := by
  ext n ⟨x, hx⟩
  change ULift.up (x.down.1, _) = x
  have hx' : x.down = baseZ _ := hx
  apply ULift.ext
  change (x.down.1, _) = x.down
  rw [hx']
  rfl

def retr : CategoryTheory.RetractArrow fmap.{u} A.{u}.ι where
  i := Arrow.homMk (𝟙 _) incl1 (by simp [fmap_incl1])
  r := Arrow.homMk (𝟙 _) proj (by simp [fmap])
  retract := by
    ext
    · rfl
    · rfl

theorem anodyne_fmap : SSet.anodyneExtensions fmap.{u} :=
  MorphismProperty.of_retract retr anodyne_A

def baseD (r : ℕ) : D.{u} _⦋r⦌ :=
  ⟨⟨fun _ => false, ⟨fun _ => 0, fun _ => le_rfl, by funext i; simp [pat]⟩⟩⟩

lemma fmap_app {r : ℕ} (z : A.{u}.toSSet _⦋r⦌) : fmap.{u}.app _ z = baseD r := by
  obtain ⟨⟨x⟩, hx⟩ := z
  have : x = baseZ _ := hx
  subst this
  rfl

lemma pat_const {m : ℕ} (g : Fin (m+1) → Fin 3) (hg : Monotone g)
    (h : pat g = fun _ => false) (a b : Fin (m+1)) : g a = g b := by
  have key : ∀ a b : Fin (m+1), a ≤ b → g a = g b := by
    intro a b hab
    by_contra hne
    have hlt : g a < g b := lt_of_le_of_ne (hg hab) hne
    obtain ⟨k, -, -, hk⟩ := (jump_iff g hg a b hab).2 hlt
    have := congrFun h k
    simp [pat, hk] at this
  rcases le_total a b with hab | hab
  · exact key a b hab
  · exact (key b a hab).symm

lemma pat_of_const {m : ℕ} (g : Fin (m+1) → Fin 3) (h : ∀ a b, g a = g b) :
    pat g = fun _ => false := by
  funext k; simp [pat, h k.castSucc k.succ]

lemma dinv {n : ℕ} (x : D.{u} _⦋n+1⦌) (i : Fin (n+2))
    (h : ∀ k : Fin (n+2), k ≠ i → D.δ k x = baseD n) : D.δ i x = baseD n := by
  obtain ⟨⟨p, f, hf, rfl⟩⟩ := x
  have hfm := mono_of hf
  have hface : ∀ k : Fin (n+2), (D.{u}.δ k (⟨⟨pat f, f, hf, rfl⟩⟩ : D.{u} _⦋n+1⦌)).down.1 =
      pat (f ∘ k.succAbove) := fun k =>
    pmap_pat _ (SimplexCategory.δ k).toOrderHom.monotone f hfm
  have hc : ∀ k : Fin (n+2), k ≠ i → ∀ a b, f (k.succAbove a) = f (k.succAbove b) := by
    intro k hk a b
    have e := congrArg (fun z => z.down.1) (h k hk)
    simp only at e
    rw [hface k] at e
    exact pat_const (f ∘ k.succAbove) (hfm.comp (Fin.strictMono_succAbove k).monotone) e a b
  apply ULift.ext; apply Subtype.ext
  rw [hface i]
  apply pat_of_const
  intro a b
  simp only [Function.comp]
  set va := i.succAbove a
  set vb := i.succAbove b
  have hai : va ≠ i := Fin.succAbove_ne i a
  have hbi : vb ≠ i := Fin.succAbove_ne i b
  by_cases hab : va = vb
  · rw [hab]
  · have h1 : f va = f i := by
      obtain ⟨a1, ha1⟩ := Fin.exists_succAbove_eq (y := vb) hab
      obtain ⟨i1, hi1⟩ := Fin.exists_succAbove_eq (y := vb) (Ne.symm hbi)
      have := hc vb hbi a1 i1
      rwa [ha1, hi1] at this
    have h2 : f vb = f i := by
      obtain ⟨b1, hb1⟩ := Fin.exists_succAbove_eq (y := va) (Ne.symm hab)
      obtain ⟨i1, hi1⟩ := Fin.exists_succAbove_eq (y := va) (Ne.symm hai)
      have := hc va hai b1 i1
      rwa [hb1, hi1] at this
    rw [h1, h2]

lemma J_le_mono : SSet.modelCategoryQuillen.J.{u} ≤ MorphismProperty.monomorphisms SSet.{u} := by
  intro _ _ f hf
  simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hf
  obtain ⟨n, ⟨i⟩⟩ := hf
  exact (inferInstance : Mono (SSet.horn.{u} (n+1) i).ι)

lemma pushouts_le_mono :
    SSet.modelCategoryQuillen.J.{u}.pushouts ≤ MorphismProperty.monomorphisms SSet.{u} := by
  rw [MorphismProperty.pushouts_le_iff]
  exact J_le_mono

instance : (MorphismProperty.monomorphisms SSet.{u}).IsStableUnderTransfiniteComposition.{u} :=
  ⟨fun _ _ _ _ _ => inferInstance⟩

lemma no_iso : ¬ IsIso fmap.{u} := by
  intro hI
  let e : D.{u} _⦋1⦌ := ⟨⟨![true], by decide⟩⟩
  have h1 : fmap.{u}.app _ ((inv fmap.{u}).app _ e) = e := by
    have := congrArg (fun φ => φ.app (op ⦋1⦌) e) (IsIso.inv_hom_id fmap.{u})
    exact this
  rw [fmap_app] at h1
  have := congrArg (fun z => z.down.1 0) h1
  simp [baseD, e] at this

theorem not_tc : ¬ MorphismProperty.transfiniteCompositions.{u}
    SSet.modelCategoryQuillen.J.{u}.pushouts fmap.{u} := by
  intro h
  rw [MorphismProperty.transfiniteCompositions_iff] at h
  obtain ⟨J, _, _, _, _, ⟨hc⟩⟩ := h
  by_cases hmax : IsMax (⊥ : J)
  · have hall : ∀ j : J, IsMax j := fun j b _ => (hmax bot_le).trans bot_le
    let hc' : (MorphismProperty.isomorphisms SSet.{u}).TransfiniteCompositionOfShape J fmap :=
      { toTransfiniteCompositionOfShape := hc.toTransfiniteCompositionOfShape
        map_mem := fun j hj => (hj (hall j)).elim }
    exact no_iso hc'.isIso
  · obtain ⟨A', B', p, t, g, hp, hpo⟩ := hc.map_mem ⊥ hmax
    simp only [SSet.modelCategoryQuillen.J, MorphismProperty.iSup_iff] at hp
    obtain ⟨n, ⟨i⟩⟩ := hp
    let φ : (⊥ : J) ⟶ Order.succ ⊥ := homOfLE (Order.le_succ ⊥)
    let G := hc.incl.app (Order.succ ⊥)
    have hG : Mono G := (hc.ofLE pushouts_le_mono).mem_incl_app (Order.succ ⊥)
    -- values coming from the bottom stage are base simplices
    have hbot : ∀ (r : ℕ) (y : (hc.F.obj ⊥) _⦋r⦌),
        G.app _ ((hc.F.map φ).app _ y) = baseD r := by
      intro r y
      have e1 : hc.F.map φ ≫ G = hc.incl.app ⊥ := by
        have := hc.incl.naturality φ
        rw [Functor.const_obj_map] at this
        exact this.trans (Category.comp_id (hc.incl.app ⊥))
      have e2 : hc.incl.app ⊥ = hc.isoBot.hom ≫ fmap := (Iso.inv_comp_eq _).1 hc.fac
      have := congrArg (fun ψ => ψ.app (op ⦋r⦌) y) (e1.trans e2)
      exact this.trans (fmap_app _)
    let top : (Δ[n+1] : SSet.{u}) _⦋n+1⦌ := SSet.stdSimplex.objEquiv.symm (𝟙 _)
    let fc : Fin (n+2) → (Δ[n+1] : SSet.{u}) _⦋n⦌ :=
      fun k => SSet.stdSimplex.objEquiv.symm (SimplexCategory.δ k)
    have hfc : ∀ k, (Δ[n+1] : SSet.{u}).δ k top = fc k := fun k => rfl
    let τ := G.app _ (g.app _ top)
    have hGg : ∀ k, G.app _ (g.app _ (fc k)) = D.δ k τ := by
      intro k
      rw [← hfc k]
      simp only [SimplicialObject.δ, τ]
      rw [NatTrans.naturality_apply g, NatTrans.naturality_apply G]
      rfl
    have hface : ∀ k, k ≠ i → D.δ k τ = baseD n := by
      intro k hk
      rw [← hGg k]
      have hmem : fc k ∈ (SSet.horn.{u} (n+1) i).obj (op ⦋n⦌) :=
        (SSet.objEquiv_symm_δ_mem_horn_iff k i).2 hk
      let z : (SSet.horn.{u} (n+1) i).toSSet _⦋n⦌ := ⟨fc k, hmem⟩
      have hw := congrArg (fun ψ => ψ.app (op ⦋n⦌) z) hpo.w
      change (hc.F.map φ).app _ (t.app _ z) = g.app _ (fc k) at hw
      rw [← hw]
      exact hbot n _
    have hi := dinv τ i hface
    let a0 : A.{u}.toSSet _⦋n⦌ := ⟨⟨baseZ n⟩, rfl⟩
    let y0 := hc.isoBot.inv.app _ a0
    have heq : g.app _ (fc i) = (hc.F.map φ).app _ y0 := by
      have hinj : Function.Injective (G.app (op ⦋n⦌)) := by
        rw [← mono_iff_injective]
        exact (NatTrans.mono_iff_mono_app G).1 hG _
      apply hinj
      rw [hGg i, hi, hbot n y0]
    have hpo' := hpo.map ((evaluation _ _).obj (op ⦋n⦌))
    have hpb := Limits.Types.isPullback_of_isPushout hpo'.flip
      (fun a b hab => Subtype.ext hab)
    obtain ⟨z, hz, -⟩ := Limits.Types.exists_of_isPullback hpb (fc i) y0 heq
    have hmem : fc i ∈ (SSet.horn.{u} (n+1) i).obj (op ⦋n⦌) := by
      rw [← hz]; exact z.2
    exact ((SSet.objEquiv_symm_δ_notMem_horn_iff i i).2 rfl) hmem

end OMA.Aux188003

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_188003.main) := by
  intro h
  exact OMA.Aux188003.not_tc (h _ _ OMA.Aux188003.fmap OMA.Aux188003.anodyne_fmap)
