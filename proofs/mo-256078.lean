import OMAStatements.S_mo_256078
import Mathlib

namespace OMA.Aux256078
open OMA.S_mo_256078

abbrev X0 : F₂ := FreeGroup.of (0 : Fin 2)
abbrev Y0 : F₂ := FreeGroup.of (1 : Fin 2)

def mkE (u v : F₂) : F₂ →* F₂ := FreeGroup.lift (fun i : Fin 2 => if i = 0 then u else v)

lemma mkE_x (u v : F₂) : mkE u v X0 = u := by
  simp [mkE, FreeGroup.lift_apply_of]

lemma mkE_y (u v : F₂) : mkE u v Y0 = v := by
  simp [mkE, FreeGroup.lift_apply_of]

lemma hom_ext2 {M : Type} [Group M] (φ ψ : F₂ →* M) (hx : φ X0 = ψ X0) (hy : φ Y0 = ψ Y0) :
    φ = ψ := by
  apply FreeGroup.ext_hom
  intro i
  match i with
  | 0 => exact hx
  | 1 => exact hy

lemma surj_of (ψ : F₂ →* F₂) (p q : F₂) (hp : ψ p = X0) (hq : ψ q = Y0) :
    Function.Surjective ψ := by
  rw [← MonoidHom.range_eq_top, eq_top_iff, ← FreeGroup.closure_range_of, Subgroup.closure_le]
  rintro _ ⟨i, rfl⟩
  match i with
  | 0 => exact ⟨p, hp⟩
  | 1 => exact ⟨q, hq⟩

def eS : F₂ →* F₂ := mkE Y0⁻¹ X0
def eT : F₂ →* F₂ := mkE X0 (X0 * Y0)
def eA : F₂ →* F₂ := mkE X0 (X0 * X0 * Y0)
def eAi : F₂ →* F₂ := mkE X0 (X0⁻¹ * X0⁻¹ * Y0)
def eB : F₂ →* F₂ := mkE (X0 * Y0 * Y0) Y0
def eBi : F₂ →* F₂ := mkE (X0 * Y0⁻¹ * Y0⁻¹) Y0
def eJ : F₂ →* F₂ := mkE X0⁻¹ Y0⁻¹
def eR : F₂ →* F₂ := mkE X0 Y0⁻¹

lemma sS : Function.Surjective eS := surj_of _ Y0 X0⁻¹ (by simp [mkE_x, mkE_y, eS]) (by simp [mkE_x, mkE_y, eS])
lemma sT : Function.Surjective eT := surj_of _ X0 (X0⁻¹ * Y0) (by simp [mkE_x, mkE_y, eT]) (by simp [mkE_x, mkE_y, eT])
lemma sA : Function.Surjective eA :=
  surj_of _ X0 (X0⁻¹ * X0⁻¹ * Y0) (by simp [mkE_x, mkE_y, eA]) (by simp [mkE_x, mkE_y, eA, mul_assoc])
lemma sAi : Function.Surjective eAi :=
  surj_of _ X0 (X0 * X0 * Y0) (by simp [mkE_x, mkE_y, eAi]) (by simp [mkE_x, mkE_y, eAi, mul_assoc])
lemma sB : Function.Surjective eB :=
  surj_of _ (X0 * Y0⁻¹ * Y0⁻¹) Y0 (by simp [mkE_x, mkE_y, eB, mul_assoc]) (by simp [mkE_x, mkE_y, eB])
lemma sBi : Function.Surjective eBi :=
  surj_of _ (X0 * Y0 * Y0) Y0 (by simp [mkE_x, mkE_y, eBi, mul_assoc]) (by simp [mkE_x, mkE_y, eBi])
lemma sJ : Function.Surjective eJ := surj_of _ X0⁻¹ Y0⁻¹ (by simp [mkE_x, mkE_y, eJ]) (by simp [mkE_x, mkE_y, eJ])
lemma sR : Function.Surjective eR := surj_of _ X0 Y0⁻¹ (by simp [mkE_x, mkE_y, eR]) (by simp [mkE_x, mkE_y, eR])

variable {G : Type} [Group G]

def preH (ψ : F₂ →* F₂) (hψ : Function.Surjective ψ) (a : SurjHom G) : SurjHom G :=
  ⟨a.val.comp ψ, a.property.comp hψ⟩

def pre (ψ : F₂ →* F₂) (hψ : Function.Surjective ψ) : GenClasses G → GenClasses G :=
  Quotient.map (preH ψ hψ) (by
    rintro a b ⟨g, hg⟩
    exact ⟨g, fun x => hg (ψ x)⟩)

lemma pre_mk (ψ : F₂ →* F₂) (hψ : Function.Surjective ψ) (a : SurjHom G) :
    pre ψ hψ (Quotient.mk _ a : GenClasses G) = Quotient.mk _ (preH ψ hψ a) := rfl

lemma pre_pre (ψ₁ ψ₂ : F₂ →* F₂) (h₁ : Function.Surjective ψ₁) (h₂ : Function.Surjective ψ₂)
    (c : GenClasses G) : pre ψ₂ h₂ (pre ψ₁ h₁ c) = pre (ψ₁.comp ψ₂) (h₁.comp h₂) c := by
  induction c using Quotient.ind
  rfl

lemma pre_rel (ψ₁ ψ₂ : F₂ →* F₂) (h₁ : Function.Surjective ψ₁) (h₂ : Function.Surjective ψ₂)
    (u : F₂) (hx : ψ₂ X0 = u * ψ₁ X0 * u⁻¹) (hy : ψ₂ Y0 = u * ψ₁ Y0 * u⁻¹)
    (c : GenClasses G) : pre ψ₁ h₁ c = pre ψ₂ h₂ c := by
  have he : ψ₂ = (MulAut.conj u).toMonoidHom.comp ψ₁ :=
    hom_ext2 _ _ (by simp [mkE_x, mkE_y, hx]) (by simp [mkE_x, mkE_y, hy])
  induction c using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    refine ⟨a.val u, fun w => ?_⟩
    show a.val (ψ₂ w) = a.val u * a.val (ψ₁ w) * (a.val u)⁻¹
    rw [he]
    simp

lemma pre_id (ψ : F₂ →* F₂) (h : Function.Surjective ψ) (hx : ψ X0 = X0) (hy : ψ Y0 = Y0)
    (c : GenClasses G) : pre ψ h c = c := by
  have he : ψ = MonoidHom.id F₂ := hom_ext2 _ _ (by simp [mkE_x, mkE_y, hx]) (by simp [mkE_x, mkE_y, hy])
  induction c using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    refine ⟨1, fun w => ?_⟩
    show a.val w = 1 * a.val (ψ w) * 1⁻¹
    rw [he]
    simp

lemma aut_mul (φ ψ : MulAut G) (c : GenClasses G) :
    autOnClasses (φ * ψ) c = autOnClasses φ (autOnClasses ψ c) := by
  induction c using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    refine ⟨1, fun w => ?_⟩
    simp [mkE_x, mkE_y, postcompose]

lemma aut_one (c : GenClasses G) : autOnClasses (1 : MulAut G) c = c := by
  induction c using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    refine ⟨1, fun w => ?_⟩
    simp [mkE_x, mkE_y, postcompose]

lemma aut_pre (φ : MulAut G) (ψ : F₂ →* F₂) (h : Function.Surjective ψ) (c : GenClasses G) :
    autOnClasses φ (pre ψ h c) = pre ψ h (autOnClasses φ c) := by
  induction c using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    refine ⟨1, fun w => ?_⟩
    simp [mkE_x, mkE_y, postcompose, preH]

lemma aut_conj (g : G) (c : GenClasses G) : autOnClasses (MulAut.conj g) c = c := by
  induction c using Quotient.ind with
  | _ a =>
    apply Quotient.sound
    refine ⟨g⁻¹, fun w => ?_⟩
    simp [mkE_x, mkE_y, postcompose, mul_assoc]

lemma aut_congr (φ φ' : MulAut G) (h : (QuotientGroup.mk φ : Outer G) = QuotientGroup.mk φ')
    (c : GenClasses G) : autOnClasses φ c = autOnClasses φ' c := by
  rw [QuotientGroup.eq] at h
  obtain ⟨g, hg⟩ := h
  have : φ' = φ * MulAut.conj g := by rw [hg]; group
  rw [this, aut_mul, aut_conj]


def Mv (P : Subgroup (Outer G)) (p : P) (c d : GenClasses G) : Prop :=
  ∃ φ : MulAut G, (QuotientGroup.mk φ : Outer G) = p.val ∧ autOnClasses φ c = d

lemma Mv_one (P : Subgroup (Outer G)) (c : GenClasses G) : Mv P 1 c c :=
  ⟨1, by simp, aut_one c⟩

lemma Mv_trans {P : Subgroup (Outer G)} {p q : P} {c d e : GenClasses G}
    (h1 : Mv P p c d) (h2 : Mv P q d e) : Mv P (q * p) c e := by
  obtain ⟨φ, hφ, rfl⟩ := h1
  obtain ⟨ψ, hψ, rfl⟩ := h2
  exact ⟨ψ * φ, by simp [mkE_x, mkE_y, QuotientGroup.mk_mul, hφ, hψ], aut_mul _ _ _⟩

lemma Mv_pre {P : Subgroup (Outer G)} {p : P} {c d : GenClasses G} (h : Mv P p c d)
    (ψ : F₂ →* F₂) (hψ : Function.Surjective ψ) : Mv P p (pre ψ hψ c) (pre ψ hψ d) := by
  obtain ⟨φ, hφ, rfl⟩ := h
  exact ⟨φ, hφ, aut_pre _ _ _ _⟩

lemma Mv_inv {P : Subgroup (Outer G)} {p : P} {c d : GenClasses G} (h : Mv P p c d) :
    Mv P p⁻¹ d c := by
  obtain ⟨φ, hφ, rfl⟩ := h
  refine ⟨φ⁻¹, by simp [mkE_x, mkE_y, QuotientGroup.mk_inv, hφ], ?_⟩
  rw [← aut_mul, inv_mul_cancel, aut_one]

lemma Mv_func {P : Subgroup (Outer G)} {p : P} {c d d' : GenClasses G} (h : Mv P p c d)
    (h' : Mv P p c d') : d = d' := by
  obtain ⟨φ, hφ, rfl⟩ := h
  obtain ⟨φ', hφ', rfl⟩ := h'
  exact aut_congr φ φ' (hφ.trans hφ'.symm) c

lemma ksq (k : Klein) : k * k = 1 := by revert k; decide
lemma kinv (k : Klein) : k⁻¹ = k := by revert k; decide
lemma ksq' (k l : Klein) : k * (k * l) = l := by rw [← mul_assoc, ksq, one_mul]
lemma kfin : ∀ u v : Klein, u ≠ 1 → v ≠ 1 → u ≠ v → u * v ≠ v ∧ v * u ≠ u := by decide
lemma kother : ∀ k : Klein, ∃ z : Klein, z ≠ 1 ∧ z ≠ k := by decide
lemma kfour (kx ky : Klein) (hx : kx = Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2)))
    (hy : ky = Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))) :
    ∀ k : Klein, k = 1 ∨ k = kx ∨ k = ky ∨ k = kx * ky := by
  subst hx hy; decide

lemma klein_gen (f : G →* Klein) (a : SurjHom G) (hs : Function.Surjective (f.comp a.val))
    (k : Klein) (hx : f (a.val X0) = 1 ∨ f (a.val X0) = k)
    (hy : f (a.val Y0) = 1 ∨ f (a.val Y0) = k) : False := by
  have hk : k * k = 1 := ksq k
  have key : ∀ w : F₂, f (a.val w) = 1 ∨ f (a.val w) = k := by
    intro w
    have hw : w ∈ Subgroup.closure (Set.range (FreeGroup.of : Fin 2 → F₂)) := by
      rw [FreeGroup.closure_range_of]; trivial
    induction hw using Subgroup.closure_induction with
    | mem x hx' =>
      obtain ⟨i, rfl⟩ := hx'
      match i with
      | 0 => exact hx
      | 1 => exact hy
    | one => left; simp
    | mul x y _ _ h1 h2 =>
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [mkE_x, mkE_y, h1, h2, hk]
    | inv x _ h1 =>
      rcases h1 with h1 | h1 <;> simp [mkE_x, mkE_y, h1, kinv]
  obtain ⟨z, hz1, hzk⟩ := kother k
  obtain ⟨w, hw⟩ := hs z
  rcases key w with h | h
  · exact hz1 (hw.symm.trans h)
  · exact hzk (hw.symm.trans h)

lemma ind_pre (f : G →* Klein) (hf : Function.Surjective f) (ψ : F₂ →* F₂)
    (h : Function.Surjective ψ)
    (hx : ∀ a : SurjHom G, f (a.val (ψ X0)) = f (a.val X0))
    (hy : ∀ a : SurjHom G, f (a.val (ψ Y0)) = f (a.val Y0)) (c : GenClasses G) :
    induced f hf (pre ψ h c) = induced f hf c := by
  induction c using Quotient.ind with
  | _ a =>
    apply Subtype.ext
    exact hom_ext2 _ _ (hx a) (hy a)

lemma kl_eval (f : G →* Klein) (hf : Function.Surjective f) (ψ : F₂ →* F₂)
    (h : Function.Surjective ψ) (a : SurjHom G)
    (heq : induced f hf (pre ψ h (Quotient.mk _ a)) = induced f hf (Quotient.mk _ a)) :
    f (a.val (ψ X0)) = f (a.val X0) ∧ f (a.val (ψ Y0)) = f (a.val Y0) := by
  have := congrArg Subtype.val heq
  exact ⟨congrArg (fun φ : F₂ →* Klein => φ X0) this,
    congrArg (fun φ : F₂ →* Klein => φ Y0) this⟩

lemma pow_mod2 {M : Type} [Monoid M] (x : M) (hx : x * x = 1) (a : ℕ) :
    x ^ a = x ^ (a % 2) := by
  conv_lhs => rw [← Nat.mod_add_div a 2]
  rw [pow_add, pow_mul, sq, hx, one_pow, mul_one]

lemma step_S (a b : SurjHom G) (h1 : b.val X0 = (a.val Y0)⁻¹) (h2 : b.val Y0 = a.val X0) :
    (Quotient.mk _ b : GenClasses G) = pre eS sS (Quotient.mk _ a) := by
  rw [pre_mk]
  congr 1
  apply Subtype.ext
  exact hom_ext2 _ _ (by simp [mkE_x, mkE_y, preH, eS, h1]) (by simp [mkE_x, mkE_y, preH, eS, h2])

lemma step_T (a b : SurjHom G) (h1 : b.val X0 = a.val X0) (h2 : b.val Y0 = a.val X0 * a.val Y0) :
    (Quotient.mk _ b : GenClasses G) = pre eT sT (Quotient.mk _ a) := by
  rw [pre_mk]
  congr 1
  apply Subtype.ext
  exact hom_ext2 _ _ (by simp [mkE_x, mkE_y, preH, eT, h1]) (by simp [mkE_x, mkE_y, preH, eT, h2])

lemma kl_eval2 (f : G →* Klein) (hf : Function.Surjective f) (ψ₁ ψ₂ : F₂ →* F₂)
    (h₁ : Function.Surjective ψ₁) (h₂ : Function.Surjective ψ₂) (a : SurjHom G)
    (heq : induced f hf (pre ψ₂ h₂ (pre ψ₁ h₁ (Quotient.mk _ a : GenClasses G))) =
      induced f hf (Quotient.mk _ a : GenClasses G)) :
    f (a.val (ψ₁ (ψ₂ X0))) = f (a.val X0) ∧ f (a.val (ψ₁ (ψ₂ Y0))) = f (a.val Y0) := by
  exact kl_eval f hf (ψ₁.comp ψ₂) (h₁.comp h₂) a
    ((congrArg (induced f hf) (pre_pre ψ₁ ψ₂ h₁ h₂ (Quotient.mk _ a))).symm.trans heq)

lemma kl_eval3 (f : G →* Klein) (hf : Function.Surjective f) (ψ₁ ψ₂ ψ₃ : F₂ →* F₂)
    (h₁ : Function.Surjective ψ₁) (h₂ : Function.Surjective ψ₂) (h₃ : Function.Surjective ψ₃)
    (a : SurjHom G)
    (heq : induced f hf (pre ψ₃ h₃ (pre ψ₂ h₂ (pre ψ₁ h₁ (Quotient.mk _ a : GenClasses G)))) =
      induced f hf (Quotient.mk _ a : GenClasses G)) :
    f (a.val (ψ₁ (ψ₂ (ψ₃ X0)))) = f (a.val X0) ∧ f (a.val (ψ₁ (ψ₂ (ψ₃ Y0)))) = f (a.val Y0) := by
  have e1 := pre_pre ψ₁ ψ₂ h₁ h₂ (Quotient.mk _ a : GenClasses G)
  have e2 := pre_pre (ψ₁.comp ψ₂) ψ₃ (h₁.comp h₂) h₃ (Quotient.mk _ a : GenClasses G)
  exact kl_eval f hf ((ψ₁.comp ψ₂).comp ψ₃) ((h₁.comp h₂).comp h₃) a
    ((congrArg (induced f hf) ((congrArg (pre ψ₃ h₃) e1).trans e2)).symm.trans heq)

lemma r1 (c : GenClasses G) : pre eS sS (pre eS sS c) = pre eJ sJ c := by
  simp only [pre_pre]
  exact pre_rel _ _ _ _ 1
    (by simp only [eS, eJ, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eS, eJ, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma r2 (c : GenClasses G) :
    pre eS sS (pre eS sS (pre eT sT c)) = pre eT sT (pre eJ sJ c) := by
  simp only [pre_pre]
  exact pre_rel _ _ _ _ X0⁻¹
    (by simp only [eS, eT, eJ, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eS, eT, eJ, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma r3 (c : GenClasses G) :
    pre eS sS (pre eS sS (pre eT sT (pre eS sS c))) = pre eT sT (pre eS sS (pre eJ sJ c)) := by
  simp only [pre_pre]
  exact pre_rel _ _ _ _ Y0
    (by simp only [eS, eT, eJ, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eS, eT, eJ, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma r4 (c : GenClasses G) : pre eT sT (pre eT sT c) = pre eA sA c := by
  simp only [pre_pre]
  exact pre_rel _ _ _ _ 1
    (by simp only [eT, eA, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eT, eA, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma r5 (c : GenClasses G) :
    pre eT sT (pre eT sT (pre eS sS c)) = pre eS sS (pre eBi sBi c) := by
  simp only [pre_pre]
  exact pre_rel _ _ _ _ (Y0 * Y0)
    (by simp only [eS, eT, eBi, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eS, eT, eBi, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma r6 (c : GenClasses G) :
    pre eT sT (pre eS sS (pre eT sT c)) = pre eS sS (pre eT sT (pre eS sS (pre eB sB c))) := by
  simp only [pre_pre]
  exact pre_rel _ _ _ _ Y0⁻¹
    (by simp only [eS, eT, eB, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eS, eT, eB, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma r7 (c : GenClasses G) :
    pre eT sT (pre eS sS (pre eT sT (pre eS sS c))) =
      pre eS sS (pre eT sT (pre eJ sJ (pre eAi sAi c))) := by
  simp only [pre_pre]
  exact pre_rel _ _ _ _ X0⁻¹
    (by simp only [eS, eT, eJ, eAi, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eS, eT, eJ, eAi, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma r8 (c : GenClasses G) : pre eS sS (pre eS sS (pre eS sS (pre eS sS c))) = c := by
  simp only [pre_pre]
  exact pre_id _ _
    (by simp only [eS, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eS, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma r9 (c : GenClasses G) :
    pre eS sS (pre eT sT (pre eS sS (pre eT sT (pre eS sS (pre eT sT c))))) = c := by
  simp only [pre_pre]
  exact pre_id _ _
    (by simp only [eS, eT, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eS, eT, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma rAA (c : GenClasses G) : pre eAi sAi (pre eA sA c) = c := by
  simp only [pre_pre]
  exact pre_id _ _
    (by simp only [eA, eAi, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eA, eAi, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma rBB (c : GenClasses G) : pre eBi sBi (pre eB sB c) = c := by
  simp only [pre_pre]
  exact pre_id _ _
    (by simp only [eB, eBi, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eB, eBi, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma rJJ (c : GenClasses G) : pre eJ sJ (pre eJ sJ c) = c := by
  simp only [pre_pre]
  exact pre_id _ _
    (by simp only [eJ, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eJ, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma rRR (c : GenClasses G) : pre eR sR (pre eR sR c) = c := by
  simp only [pre_pre]
  exact pre_id _ _
    (by simp only [eR, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eR, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma rRAR (c : GenClasses G) : pre eR sR (pre eA sA (pre eR sR c)) = pre eAi sAi c := by
  simp only [pre_pre]
  exact pre_rel _ _ _ _ (X0⁻¹ * X0⁻¹)
    (by simp only [eR, eA, eAi, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eR, eA, eAi, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

lemma rRBR (c : GenClasses G) : pre eR sR (pre eB sB (pre eR sR c)) = pre eBi sBi c := by
  simp only [pre_pre]
  exact pre_rel _ _ _ _ 1
    (by simp only [eR, eB, eBi, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group)
    (by simp only [eR, eB, eBi, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv] <;> group) c

theorem final : ¬ (type_of% @OMA.S_mo_256078.main) := by
  rintro ⟨G, _, _, n, hn0, hn1, hn2, -, -, f, hf, hsurj, hcard, ⟨P, ⟨e⟩, hreg⟩, htrans⟩
  -- a surjection onto Klein
  let kx : Klein := Multiplicative.ofAdd ((1 : ZMod 2), (0 : ZMod 2))
  let ky : Klein := Multiplicative.ofAdd ((0 : ZMod 2), (1 : ZMod 2))
  let kq0 : F₂ →* Klein := FreeGroup.lift (fun i : Fin 2 => if i = 0 then kx else ky)
  have hkq : Function.Surjective kq0 := by
    intro k
    rcases kfour kx ky rfl rfl k with h | h | h | h
    · exact ⟨1, by simp [mkE_x, mkE_y, h]⟩
    · exact ⟨X0, by simp [mkE_x, mkE_y, kq0, h, FreeGroup.lift_apply_of]⟩
    · exact ⟨Y0, by simp [mkE_x, mkE_y, kq0, h, FreeGroup.lift_apply_of]⟩
    · exact ⟨X0 * Y0, by simp [mkE_x, mkE_y, kq0, h, FreeGroup.lift_apply_of]⟩
  obtain ⟨c0, -⟩ := hsurj ⟨kq0, hkq⟩
  induction c0 using Quotient.inductionOn with
  | _ a0 =>
  set c0 : GenClasses G := Quotient.mk _ a0 with hc0
  -- P is commutative
  have hcomm : ∀ p q : P, p * q = q * p := fun p q =>
    e.injective (by rw [map_mul, map_mul, mul_comm])
  letI : CommGroup P := { (inferInstance : Group P) with mul_comm := hcomm }
  -- uniqueness
  have huniq : ∀ (p : P) (c : GenClasses G), Mv P p c c → p = 1 := by
    intro p c h
    obtain ⟨p0, -, hu⟩ := hreg.2 c c rfl
    exact (hu p h).trans (hu 1 (Mv_one P c)).symm
  -- P preserves induced
  have hPind : ∀ (p : P) (c d : GenClasses G), Mv P p c d → induced f hf d = induced f hf c := by
    rintro p c d ⟨φ, hφ, rfl⟩
    exact hreg.1 φ (by rw [hφ]; exact p.prop) c
  -- Klein basis
  have hs0 : Function.Surjective (f.comp a0.val) := (induced f hf c0).property
  have hu : f (a0.val X0) ≠ 1 := fun h =>
    klein_gen f a0 hs0 (f (a0.val Y0)) (Or.inl h) (Or.inr rfl)
  have hv : f (a0.val Y0) ≠ 1 := fun h =>
    klein_gen f a0 hs0 (f (a0.val X0)) (Or.inr rfl) (Or.inl h)
  have huv : f (a0.val X0) ≠ f (a0.val Y0) := fun h =>
    klein_gen f a0 hs0 (f (a0.val X0)) (Or.inr rfl) (Or.inr h.symm)
  -- fibers kept by A, Ai, B, Bi, J, R
  have iA : ∀ c, induced f hf (pre eA sA c) = induced f hf c :=
    ind_pre f hf _ _ (fun a => by simp [mkE_x, mkE_y, eA])
      (fun a => by simp [mkE_x, mkE_y, eA, mul_assoc, ksq'])
  have iAi : ∀ c, induced f hf (pre eAi sAi c) = induced f hf c :=
    ind_pre f hf _ _ (fun a => by simp [mkE_x, mkE_y, eAi])
      (fun a => by simp [mkE_x, mkE_y, eAi, mul_assoc, ksq', kinv])
  have iB : ∀ c, induced f hf (pre eB sB c) = induced f hf c :=
    ind_pre f hf _ _ (fun a => by simp [mkE_x, mkE_y, eB, mul_assoc, ksq])
      (fun a => by simp [mkE_x, mkE_y, eB])
  have iBi : ∀ c, induced f hf (pre eBi sBi c) = induced f hf c :=
    ind_pre f hf _ _ (fun a => by simp [mkE_x, mkE_y, eBi, mul_assoc, ksq, kinv])
      (fun a => by simp [mkE_x, mkE_y, eBi])
  have iJ : ∀ c, induced f hf (pre eJ sJ c) = induced f hf c :=
    ind_pre f hf _ _ (fun a => by simp [mkE_x, mkE_y, eJ, kinv]) (fun a => by simp [mkE_x, mkE_y, eJ, kinv])
  have iR : ∀ c, induced f hf (pre eR sR c) = induced f hf c :=
    ind_pre f hf _ _ (fun a => by simp [mkE_x, mkE_y, eR]) (fun a => by simp [mkE_x, mkE_y, eR, kinv])
  -- the elements of P
  obtain ⟨pA, hpA, -⟩ := hreg.2 c0 (pre eA sA c0) (iA c0).symm
  obtain ⟨pB, hpB, -⟩ := hreg.2 c0 (pre eB sB c0) (iB c0).symm
  obtain ⟨pJ, hpJ, -⟩ := hreg.2 c0 (pre eJ sJ c0) (iJ c0).symm
  obtain ⟨d, hpR, -⟩ := hreg.2 c0 (pre eR sR c0) (iR c0).symm
  change Mv P pA c0 (pre eA sA c0) at hpA
  change Mv P pB c0 (pre eB sB c0) at hpB
  change Mv P pJ c0 (pre eJ sJ c0) at hpJ
  change Mv P d c0 (pre eR sR c0) at hpR
  have hJ2 : pJ * pJ = 1 := by
    have h := Mv_pre hpJ eJ sJ
    rw [rJJ] at h
    exact huniq _ _ (Mv_trans hpJ h)
  have hd2 : d * d = 1 := by
    have h := Mv_pre hpR eR sR
    rw [rRR] at h
    exact huniq _ _ (Mv_trans hpR h)
  have hAinv : Mv P pA (pre eAi sAi c0) c0 := by
    have h := Mv_pre hpA eAi sAi
    rwa [rAA] at h
  have hBinv : Mv P pB (pre eBi sBi c0) c0 := by
    have h := Mv_pre hpB eBi sBi
    rwa [rBB] at h
  have hA2 : pA * pA = 1 := by
    have h1 := Mv_trans hpA (Mv_pre hpR eA sA)
    have h2 := Mv_trans hpR (Mv_pre h1 eR sR)
    rw [rRAR] at h2
    have h3 := huniq _ _ (Mv_trans h2 hAinv)
    have : pA * (d * pA * d) = pA * pA * (d * d) := by
      rw [mul_comm d pA]; group
    rw [this, hd2, mul_one] at h3
    exact h3
  have hB2 : pB * pB = 1 := by
    have h1 := Mv_trans hpB (Mv_pre hpR eB sB)
    have h2 := Mv_trans hpR (Mv_pre h1 eR sR)
    rw [rRBR] at h2
    have h3 := huniq _ _ (Mv_trans h2 hBinv)
    have : pB * (d * pB * d) = pB * pB * (d * d) := by
      rw [mul_comm d pB]; group
    rw [this, hd2, mul_one] at h3
    exact h3
  have hpAi : Mv P pA c0 (pre eAi sAi c0) := by
    have h := Mv_inv hAinv
    rwa [inv_eq_of_mul_eq_one_right hA2] at h
  have hpBi : Mv P pB c0 (pre eBi sBi c0) := by
    have h := Mv_inv hBinv
    rwa [inv_eq_of_mul_eq_one_right hB2] at h
  -- the set Z
  let Z : GenClasses G → Prop := fun c =>
    ∃ a b k : ℕ, Mv P (pA ^ a * pB ^ b * pJ ^ k) c0 c
  have Z0 : Z c0 := ⟨0, 0, 0, by simpa using Mv_one P c0⟩
  have Zstep : ∀ (ψ : F₂ →* F₂) (h : Function.Surjective ψ) (p : P),
      (p = pA ∨ p = pB ∨ p = pJ) → Mv P p c0 (pre ψ h c0) → ∀ c, Z c → Z (pre ψ h c) := by
    rintro ψ h p hp hmv c ⟨a, b, k, hc⟩
    have h1 := Mv_trans hmv (Mv_pre hc ψ h)
    rcases hp with hp | hp | hp <;> rw [hp] at h1
    · refine ⟨a + 1, b, k, ?_⟩
      have hh : pA ^ (a + 1) * pB ^ b * pJ ^ k = pA ^ a * pB ^ b * pJ ^ k * pA := by
        rw [pow_succ]; simp only [mul_comm, mul_left_comm, mul_assoc]
      rw [hh]; exact h1
    · refine ⟨a, b + 1, k, ?_⟩
      have hh : pA ^ a * pB ^ (b + 1) * pJ ^ k = pA ^ a * pB ^ b * pJ ^ k * pB := by
        rw [pow_succ]; simp only [mul_comm, mul_left_comm, mul_assoc]
      rw [hh]; exact h1
    · refine ⟨a, b, k + 1, ?_⟩
      have hh : pA ^ a * pB ^ b * pJ ^ (k + 1) = pA ^ a * pB ^ b * pJ ^ k * pJ := by
        rw [pow_succ]; simp only [mul_comm, mul_left_comm, mul_assoc]
      rw [hh]; exact h1
  have ZA := Zstep eA sA pA (Or.inl rfl) hpA
  have ZAi := Zstep eAi sAi pA (Or.inl rfl) hpAi
  have ZB := Zstep eB sB pB (Or.inr (Or.inl rfl)) hpB
  have ZBi := Zstep eBi sBi pB (Or.inr (Or.inl rfl)) hpBi
  have ZJ := Zstep eJ sJ pJ (Or.inr (Or.inr rfl)) hpJ
  -- the set Y
  let pS := pre (G := G) eS sS
  let pT := pre (G := G) eT sT
  let Y : GenClasses G → Prop := fun c => Z c ∨ ∃ d, Z d ∧
    (c = pS d ∨ c = pT d ∨ c = pT (pS d) ∨ c = pS (pT d) ∨ c = pS (pT (pS d)))
  have YS : ∀ c, Y c → Y (pS c) := by
    rintro c (hc | ⟨d, hd, rfl | rfl | rfl | rfl | rfl⟩)
    · exact Or.inr ⟨c, hc, Or.inl rfl⟩
    · exact Or.inl (by show Z (pre eS sS (pre eS sS d)); rw [r1]; exact ZJ d hd)
    · exact Or.inr ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inl rfl)))⟩
    · exact Or.inr ⟨d, hd, Or.inr (Or.inr (Or.inr (Or.inr rfl)))⟩
    · refine Or.inr ⟨pre eJ sJ d, ZJ d hd, Or.inr (Or.inl ?_)⟩
      exact r2 d
    · refine Or.inr ⟨pre eJ sJ d, ZJ d hd, Or.inr (Or.inr (Or.inl ?_))⟩
      exact r3 d
  have YT : ∀ c, Y c → Y (pT c) := by
    rintro c (hc | ⟨d, hd, rfl | rfl | rfl | rfl | rfl⟩)
    · exact Or.inr ⟨c, hc, Or.inr (Or.inl rfl)⟩
    · exact Or.inr ⟨d, hd, Or.inr (Or.inr (Or.inl rfl))⟩
    · exact Or.inl (by show Z (pre eT sT (pre eT sT d)); rw [r4]; exact ZA d hd)
    · refine Or.inr ⟨pre eBi sBi d, ZBi d hd, Or.inl ?_⟩
      exact r5 d
    · refine Or.inr ⟨pre eB sB d, ZB d hd, Or.inr (Or.inr (Or.inr (Or.inr ?_)))⟩
      exact r6 d
    · refine Or.inr ⟨pre eJ sJ (pre eAi sAi d), ZJ _ (ZAi d hd), Or.inr (Or.inr (Or.inr (Or.inl ?_)))⟩
      exact r7 d
  have YSi : ∀ c, Y (pS c) → Y c := by
    intro c h
    have := YS _ (YS _ (YS _ h))
    rwa [show pS (pS (pS (pS c))) = c from r8 c] at this
  have YTi : ∀ c, Y (pT c) → Y c := by
    intro c h
    have := YS _ (YT _ (YS _ (YT _ (YS _ h))))
    rwa [show pS (pT (pS (pT (pS (pT c))))) = c from r9 c] at this
  have Yall : ∀ a : SurjHom G, Y (Quotient.mk _ a) := by
    intro a
    have key : ∀ a b : SurjHom G, Relation.EqvGen generatorStep a b →
        (Y (Quotient.mk _ a) ↔ Y (Quotient.mk _ b)) := by
      intro a b h
      induction h with
      | rel a b hab =>
        simp only [generatorStep] at hab
        rcases hab with hab | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · rw [Quotient.sound hab]
        · rw [step_S a b h1 h2]
          exact ⟨YS _, YSi _⟩
        · rw [step_T a b h1 h2]
          exact ⟨YT _, YTi _⟩
      | refl => exact Iff.rfl
      | symm _ _ _ ih => exact ih.symm
      | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
    exact (key a0 a (htrans a0 a)).mp (Or.inl Z0)
  -- every class in the fiber of c0 lies in Z
  have Zfib : ∀ c, induced f hf c = induced f hf c0 → Z c := by
    intro c hc
    rcases (show Y c by induction c using Quotient.inductionOn with | _ a => exact Yall a)
      with hz | ⟨d, ⟨a', b', k', hd⟩, hW⟩
    · exact hz
    exfalso
    have hdi : induced f hf d = induced f hf c0 := hPind _ _ _ hd
    induction d using Quotient.inductionOn with
    | _ a =>
    have hx0 : f (a.val X0) = f (a0.val X0) :=
      congrArg (fun φ : F₂ →* Klein => φ X0) (congrArg Subtype.val hdi)
    have hy0 : f (a.val Y0) = f (a0.val Y0) :=
      congrArg (fun φ : F₂ →* Klein => φ Y0) (congrArg Subtype.val hdi)
    have kf := kfin _ _ hu hv huv
    rcases hW with rfl | rfl | rfl | rfl | rfl
    · obtain ⟨e1, -⟩ := kl_eval f hf eS sS a (hc.trans hdi.symm)
      simp only [eS, mkE_x, map_inv, kinv, hx0, hy0] at e1
      exact huv e1.symm
    · obtain ⟨-, e2⟩ := kl_eval f hf eT sT a (hc.trans hdi.symm)
      simp only [eT, mkE_y, map_mul, hx0, hy0] at e2
      exact kf.1 e2
    · have hc' := hc.trans hdi.symm
      obtain ⟨e1, -⟩ := kl_eval2 f hf eS eT sS sT a hc'
      simp only [eS, eT, MonoidHom.comp_apply, mkE_x, map_inv, kinv, hx0, hy0] at e1
      exact huv e1.symm
    · have hc' := hc.trans hdi.symm
      obtain ⟨-, e2⟩ := kl_eval2 f hf eT eS sT sS a hc'
      simp only [eS, eT, MonoidHom.comp_apply, mkE_x, mkE_y, hx0, hy0] at e2
      exact huv e2
    · have hc' := hc.trans hdi.symm
      obtain ⟨e1, -⟩ := kl_eval3 f hf eS eT eS sS sT sS a hc'
      simp only [eS, eT, MonoidHom.comp_apply, mkE_x, mkE_y, map_mul, map_inv, kinv,
        hx0, hy0] at e1
      exact kf.2 e1
  -- counting
  have hc8 : Nat.card {c : GenClasses G // induced f hf c = induced f hf c0} ≤ 8 := by
    let F : {c : GenClasses G // induced f hf c = induced f hf c0} → Fin 2 × Fin 2 × Fin 2 :=
      fun c => (⟨(Classical.choose (Zfib c.1 c.2)) % 2, Nat.mod_lt _ (by norm_num)⟩,
        ⟨(Classical.choose (Classical.choose_spec (Zfib c.1 c.2))) % 2,
          Nat.mod_lt _ (by norm_num)⟩,
        ⟨(Classical.choose (Classical.choose_spec (Classical.choose_spec (Zfib c.1 c.2)))) % 2,
          Nat.mod_lt _ (by norm_num)⟩)
    have hpar : ∀ (a b k a' b' k' : ℕ) (c c' : GenClasses G), a % 2 = a' % 2 → b % 2 = b' % 2 →
        k % 2 = k' % 2 → Mv P (pA ^ a * pB ^ b * pJ ^ k) c0 c →
        Mv P (pA ^ a' * pB ^ b' * pJ ^ k') c0 c' → c = c' := by
      intro a b k a' b' k' c c' h1 h2 h3 s s'
      rw [pow_mod2 pA hA2, pow_mod2 pB hB2, pow_mod2 pJ hJ2, h1, h2, h3] at s
      rw [pow_mod2 pA hA2, pow_mod2 pB hB2, pow_mod2 pJ hJ2] at s'
      exact Mv_func s s'
    have hF : Function.Injective F := by
      rintro ⟨c, hc⟩ ⟨c', hc'⟩ h
      simp only [F, Prod.mk.injEq, Fin.mk.injEq] at h
      obtain ⟨h1, h2, h3⟩ := h
      exact Subtype.ext (hpar _ _ _ _ _ _ c c' h1 h2 h3
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Zfib c hc))))
        (Classical.choose_spec (Classical.choose_spec (Classical.choose_spec (Zfib c' hc')))))
    have := Nat.card_le_card_of_injective F hF
    simpa using this
  have hn3 : 3 ≤ n := by omega
  have h9 : 9 ≤ n ^ 2 := by
    have := Nat.pow_le_pow_left hn3 2
    simpa using this
  have := hcard (induced f hf c0)
  omega

end OMA.Aux256078

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_256078.main) := OMA.Aux256078.final
