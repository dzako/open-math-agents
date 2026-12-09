import OMAStatements.S_mo_395170
import Mathlib

namespace O14z

open OMA.S_mo_395170
open scoped commutatorElement

def baseHom (D Q : Type) [Group D] [Group Q] : (Q → D) →* RegularWreathProduct D Q where
  toFun f := ⟨f, 1⟩
  map_one' := rfl
  map_mul' f g := by
    ext x <;> simp [RegularWreathProduct.mul_def]

theorem base_eq {D Q : Type} [Group D] [Group Q] (w : RegularWreathProduct D Q) (h : w.right = 1) :
    w = baseHom D Q w.left := by
  ext x <;> simp [baseHom, h]

theorem base_mul {D Q : Type} [Group D] [Group Q] (f g : Q → D) :
    (baseHom D Q f * baseHom D Q g) = baseHom D Q (f * g) := (map_mul _ f g).symm

noncomputable def tau : Multiplicative ℤ := Multiplicative.ofAdd 1

theorem tau_zpow (m : Multiplicative ℤ) : tau ^ (Multiplicative.toAdd m) = m := by
  simp [tau, ← ofAdd_zsmul]

section Iso

variable (p : ℕ) [NeZero p]

abbrev Kk : Subgroup (Complement p) := (filling p).ker

abbrev iota : Complement p →* LinkGroup p := QuotientGroup.mk' (relationSubgroup p)

theorem comm_K (a b : Complement p) (ha : a ∈ Kk p) (hb : b ∈ Kk p) :
    Commute (iota p a) (iota p b) := by
  have h : ⁅a, b⁆ ∈ relationSubgroup p := Subgroup.commutator_mem_commutator ha hb
  have h1 : iota p ⁅a, b⁆ = 1 := (QuotientGroup.eq_one_iff _).2 h
  rw [map_commutatorElement, commutatorElement_eq_one_iff_commute] at h1
  exact h1

noncomputable def Fbar : LinkGroup p →* Cyclic p :=
  QuotientGroup.lift (relationSubgroup p) (filling p) (Subgroup.commutator_le_left _ _)

theorem Fbar_mk (g : Complement p) : Fbar p (iota p g) = filling p g := rfl

noncomputable abbrev Aa : Subgroup (LinkGroup p) := (Fbar p).ker

theorem memA {a : Complement p} (h : iota p a ∈ Aa p) : a ∈ Kk p := by
  rw [MonoidHom.mem_ker] at h ⊢
  exact h

theorem commA (x y : Aa p) : x * y = y * x := by
  obtain ⟨x, hx⟩ := x
  obtain ⟨y, hy⟩ := y
  obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective x
  obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective y
  apply Subtype.ext
  exact (comm_K p a b (memA p hx) (memA p hy)).eq

noncomputable instance instCommA : CommGroup (Aa p) :=
  { (inferInstance : Group (Aa p)) with mul_comm := commA p }

noncomputable def Cq : Cyclic p →* LinkGroup p := (iota p).comp Monoid.Coprod.inr

noncomputable def ee (i : Cyclic p) : LinkGroup p :=
  iota p (Monoid.Coprod.inr i * Monoid.Coprod.inl tau * (Monoid.Coprod.inr i)⁻¹)

theorem ee_mem (i : Cyclic p) : ee p i ∈ Aa p := by
  rw [MonoidHom.mem_ker, ee, Fbar_mk]
  simp [filling]

noncomputable def phi (i : Cyclic p) : Multiplicative ℤ →* Aa p :=
  zpowersHom (Aa p) ⟨ee p i, ee_mem p i⟩

noncomputable def P' : (Cyclic p → Multiplicative ℤ) →* Aa p :=
  MonoidHom.noncommPiCoprod (phi p) (fun _ _ _ x y => Commute.all _ _)

theorem P'_single (i : Cyclic p) (m : Multiplicative ℤ) :
    P' p (Pi.mulSingle i m) = phi p i m := by
  rw [P']
  exact MonoidHom.noncommPiCoprod_mulSingle _ _ _

noncomputable def cA (q : Cyclic p) : Aa p →* Aa p where
  toFun a := ⟨Cq p q * a * (Cq p q)⁻¹, (MonoidHom.normal_ker _).conj_mem _ a.2 _⟩
  map_one' := by ext; simp
  map_mul' a b := by
    apply Subtype.ext
    show Cq p q * ((a : LinkGroup p) * b) * (Cq p q)⁻¹ =
      (Cq p q * a * (Cq p q)⁻¹) * (Cq p q * b * (Cq p q)⁻¹)
    group

def shiftHom (q : Cyclic p) : (Cyclic p → Multiplicative ℤ) →* (Cyclic p → Multiplicative ℤ) where
  toFun f := fun x => f (q⁻¹ * x)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem shift_single (q i : Cyclic p) (m : Multiplicative ℤ) :
    shiftHom p q (Pi.mulSingle i m) = Pi.mulSingle (q * i) m := by
  funext x
  simp only [shiftHom, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mulSingle_apply]
  congr 1
  apply propext
  constructor
  · intro h; rw [← h]; group
  · intro h; rw [h]; group

theorem cA_ee (q i : Cyclic p) :
    cA p q ⟨ee p i, ee_mem p i⟩ = ⟨ee p (q * i), ee_mem p (q * i)⟩ := by
  apply Subtype.ext
  simp only [cA, MonoidHom.coe_mk, OneHom.coe_mk, Cq, ee, MonoidHom.coe_comp,
    Function.comp_apply]
  simp only [← map_mul, ← map_inv]
  congr 1
  simp only [map_mul, map_inv, mul_inv_rev, mul_assoc]

theorem conjP (q : Cyclic p) : (cA p q).comp (P' p) = (P' p).comp (shiftHom p q) := by
  refine MonoidHom.functions_ext _ _ _ fun i m => ?_
  simp only [MonoidHom.coe_comp, Function.comp_apply, shift_single, P'_single, phi,
    zpowersHom_apply, map_zpow, cA_ee]

noncomputable def Psi : RegularWreathProduct (Multiplicative ℤ) (Cyclic p) →* LinkGroup p where
  toFun w := ((P' p w.left : Aa p) : LinkGroup p) * Cq p w.right
  map_one' := by simp
  map_mul' a b := by
    have h1 : (a * b).left = a.left * shiftHom p a.right b.left := rfl
    have h2 : (a * b).right = a.right * b.right := rfl
    have h3 := DFunLike.congr_fun (conjP p a.right) b.left
    simp only [MonoidHom.coe_comp, Function.comp_apply] at h3
    rw [h1, h2, map_mul, ← h3]
    simp only [Subgroup.coe_mul, cA, MonoidHom.coe_mk, OneHom.coe_mk, map_mul]
    group

noncomputable def Phi : Complement p →* RegularWreathProduct (Multiplicative ℤ) (Cyclic p) :=
  Monoid.Coprod.lift (zpowersHom _ (baseHom _ _ (Pi.mulSingle 1 tau))) RegularWreathProduct.inl

theorem Phi_inl : Phi p (Monoid.Coprod.inl tau) = baseHom _ _ (Pi.mulSingle 1 tau) := by
  simp [Phi, tau]

theorem Phi_inr (q : Cyclic p) : Phi p (Monoid.Coprod.inr q) = RegularWreathProduct.inl q := by
  simp [Phi]

theorem right_Phi : RegularWreathProduct.rightHom.comp (Phi p) = filling p := by
  apply Monoid.Coprod.hom_ext
  · apply MonoidHom.ext_mint
    show (Phi p (Monoid.Coprod.inl tau)).right = filling p (Monoid.Coprod.inl tau)
    rw [Phi_inl]
    simp [filling, baseHom]
  · refine MonoidHom.ext fun q => ?_
    show (Phi p (Monoid.Coprod.inr q)).right = filling p (Monoid.Coprod.inr q)
    rw [Phi_inr]
    simp [filling]

theorem rel_le : relationSubgroup p ≤ (Phi p).ker := by
  rw [relationSubgroup, Subgroup.commutator_le]
  intro a ha b hb
  rw [MonoidHom.mem_ker, map_commutatorElement, commutatorElement_eq_one_iff_commute]
  have hr : ∀ c ∈ Kk p, (Phi p c).right = 1 := by
    intro c hc
    have := DFunLike.congr_fun (right_Phi p) c
    simp only [MonoidHom.coe_comp, Function.comp_apply] at this
    rw [MonoidHom.mem_ker] at hc
    rw [← hc, ← this]
    rfl
  rw [Commute, SemiconjBy, base_eq _ (hr a ha), base_eq _ (hr b hb), base_mul, base_mul, mul_comm]

noncomputable def Phibar : LinkGroup p →* RegularWreathProduct (Multiplicative ℤ) (Cyclic p) :=
  QuotientGroup.lift (relationSubgroup p) (Phi p) (rel_le p)

theorem left_inv : (Psi p).comp (Phibar p) = MonoidHom.id _ := by
  apply QuotientGroup.monoidHom_ext
  apply Monoid.Coprod.hom_ext
  · apply MonoidHom.ext_mint
    show Psi p (Phi p (Monoid.Coprod.inl tau)) = iota p (Monoid.Coprod.inl tau)
    rw [Phi_inl]
    show ((P' p (Pi.mulSingle 1 tau) : Aa p) : LinkGroup p) * Cq p 1 = _
    rw [P'_single, map_one, mul_one]
    simp [phi, zpowersHom_apply, tau, ee]
  · refine MonoidHom.ext fun q => ?_
    show Psi p (Phi p (Monoid.Coprod.inr q)) = iota p (Monoid.Coprod.inr q)
    rw [Phi_inr]
    show ((P' p 1 : Aa p) : LinkGroup p) * Cq p q = _
    simp [Cq]

theorem base_single_mem (i : Cyclic p) : baseHom _ _ (Pi.mulSingle i tau) ∈ (Phibar p).range := by
  refine ⟨iota p (Monoid.Coprod.inr i * Monoid.Coprod.inl tau * (Monoid.Coprod.inr i)⁻¹), ?_⟩
  show Phi p (Monoid.Coprod.inr i * Monoid.Coprod.inl tau * (Monoid.Coprod.inr i)⁻¹) = _
  rw [map_mul, map_mul, map_inv, Phi_inl, Phi_inr]
  ext x
  · simp only [RegularWreathProduct.mul_def, RegularWreathProduct.inv_left,
      RegularWreathProduct.inl, baseHom, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply,
      Pi.one_apply, one_mul, inv_one, mul_one, Pi.mulSingle_apply]
    by_cases h : x = i
    · subst h; simp
    · have h' : ¬ i⁻¹ * x = 1 := fun e => h (inv_mul_eq_one.1 e).symm
      simp [h, h']
  · simp [RegularWreathProduct.mul_def, RegularWreathProduct.inl, baseHom]

theorem surj : Function.Surjective (Phibar p) := by
  intro w
  have hS : ∀ f, baseHom _ _ f ∈ (Phibar p).range := by
    intro f
    let S : Subgroup (Cyclic p → Multiplicative ℤ) := (Phibar p).range.comap (baseHom _ _)
    have hs : ∀ i m, Pi.mulSingle i m ∈ S := by
      intro i m
      have : (Pi.mulSingle i m : Cyclic p → Multiplicative ℤ) =
          (Pi.mulSingle i tau : Cyclic p → Multiplicative ℤ) ^ (Multiplicative.toAdd m) := by
        rw [← tau_zpow m]
        funext x
        simp only [Pi.pow_apply, Pi.mulSingle_apply, tau_zpow]
        split_ifs <;> simp [tau_zpow]
      rw [this]
      exact S.zpow_mem (base_single_mem p i) _
    have hf : f = ∏ i, Pi.mulSingle i (f i) := (Finset.univ_prod_mulSingle f).symm
    have : f ∈ S := by
      rw [hf]
      exact S.prod_mem fun i _ => hs i (f i)
    exact this
  have hw : w = baseHom _ _ w.left * RegularWreathProduct.inl w.right := by
    ext x <;> simp [RegularWreathProduct.mul_def, baseHom]
  obtain ⟨a, ha⟩ := hS w.left
  refine ⟨a * iota p (Monoid.Coprod.inr w.right), ?_⟩
  rw [map_mul, ha]
  rw [show Phibar p (iota p (Monoid.Coprod.inr w.right)) = RegularWreathProduct.inl w.right from
    Phi_inr p _]
  exact hw.symm

noncomputable def isoW : LinkGroup p ≃* RegularWreathProduct (Multiplicative ℤ) (Cyclic p) :=
  MulEquiv.ofBijective (Phibar p)
    ⟨Function.LeftInverse.injective (g := Psi p) (fun x => DFunLike.congr_fun (left_inv p) x),
      surj p⟩

end Iso

end O14z

namespace O14z

open OMA.S_mo_395170
open scoped commutatorElement

theorem comm1 (g h : Complement 1) : g * h = h * g := by
  let ρ : Complement 1 →* Multiplicative ℤ := Monoid.Coprod.lift (MonoidHom.id _) 1
  have hρ : (Monoid.Coprod.inl).comp ρ = MonoidHom.id _ := by
    apply Monoid.Coprod.hom_ext
    · apply MonoidHom.ext_mint
      simp [ρ]
    · refine MonoidHom.ext fun q => ?_
      have : q = 1 := Multiplicative.toAdd.injective (Subsingleton.elim _ _)
      subst this; simp
  have e : ∀ x, x = Monoid.Coprod.inl (ρ x) := fun x => (DFunLike.congr_fun hρ x).symm
  have := congrArg (Monoid.Coprod.inl : Multiplicative ℤ →* Complement 1) (mul_comm (ρ g) (ρ h))
  rwa [map_mul, map_mul, ← e g, ← e h] at this

theorem rel1 : relationSubgroup 1 = ⊥ := by
  rw [eq_bot_iff, relationSubgroup, Subgroup.commutator_le]
  intro a _ b _
  rw [Subgroup.mem_bot, commutatorElement_eq_one_iff_mul_comm]
  exact comm1 a b

noncomputable def iso1 : LinkGroup 1 ≃* Complement 1 :=
  (QuotientGroup.quotientMulEquivOfEq rel1).trans QuotientGroup.quotientBot

def hh1 : Equiv.Perm ℚ := Equiv.addRight 1
noncomputable def hh2 : Equiv.Perm ℚ := Equiv.mulRight₀ (2 : ℚ) two_ne_zero

theorem pw1 (n : ℕ) (x : ℚ) : (hh1 ^ n) x = x + n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, ih]; simp [hh1]; ring

theorem pw2 (n : ℕ) (x : ℚ) : (hh2 ^ n) x = x * 2 ^ n := by
  induction n generalizing x with
  | zero => simp
  | succ n ih => rw [pow_succ, Equiv.Perm.mul_apply, ih]; simp [hh2]; ring

theorem not_comm (m : ℕ) (hm : 0 < m) : hh2 ^ m * hh1 ^ m ≠ hh1 ^ m * hh2 ^ m := by
  intro h
  have := congrArg (fun σ : Equiv.Perm ℚ => σ 0) h
  simp only [Equiv.Perm.mul_apply, pw1, pw2] at this
  have h2 : (1 : ℚ) < 2 ^ m := one_lt_pow₀ (by norm_num) hm.ne'
  have hm' : (0 : ℚ) < m := by exact_mod_cast hm
  nlinarith

theorem conj_base {D Q : Type} [Group D] [Group Q] (q : Q) (g : Q → D) :
    RegularWreathProduct.inl q * baseHom D Q g * (RegularWreathProduct.inl q)⁻¹ =
      baseHom D Q (fun x => g (q⁻¹ * x)) := by
  ext x <;> simp [RegularWreathProduct.mul_def, RegularWreathProduct.inl, baseHom,
    RegularWreathProduct.inv_left, RegularWreathProduct.inv_right]

theorem not_iso (p : ℕ) [NeZero p] (hp : 1 < p) : ¬ Nonempty (LinkGroup p ≃* Complement p) := by
  rintro ⟨e⟩
  haveI : Fact (1 < p) := ⟨hp⟩
  set c0 : Cyclic p := Multiplicative.ofAdd 1 with hc0
  have hc0' : c0 ≠ 1 := fun h => one_ne_zero (Multiplicative.ofAdd.injective (h.trans ofAdd_zero.symm))
  set f : Cyclic p → Equiv.Perm ℚ := Pi.mulSingle 1 hh1 * Pi.mulSingle c0 hh2 with hf
  have f1 : f 1 = hh1 := by simp [hf, Pi.mulSingle_apply, Ne.symm hc0']
  have fc : f c0 = hh2 := by simp [hf, Pi.mulSingle_apply, hc0']
  let ρ : Complement p →* RegularWreathProduct (Equiv.Perm ℚ) (Cyclic p) :=
    Monoid.Coprod.lift (zpowersHom _ (baseHom _ _ f)) RegularWreathProduct.inl
  have ρt : ρ (Monoid.Coprod.inl tau) = baseHom _ _ f := by simp [ρ, tau]
  have ρc : ρ (Monoid.Coprod.inr c0) = RegularWreathProduct.inl c0 := by simp [ρ]
  set N : Subgroup (Complement p) := ((Fbar p).comp e.symm.toMonoidHom).ker with hN
  have hNc : ∀ x ∈ N, ∀ y ∈ N, x * y = y * x := by
    intro x hx y hy
    have hx' : e.symm x ∈ Aa p := hx
    have hy' : e.symm y ∈ Aa p := hy
    have := congrArg Subtype.val (commA p ⟨_, hx'⟩ ⟨_, hy'⟩)
    simp only [Subgroup.coe_mul] at this
    apply e.symm.injective
    rw [map_mul, map_mul, this]
  have hidx : 0 < N.index := by
    rw [hN, Subgroup.index_ker]
    exact Nat.card_pos
  set m := N.index with hm
  set t : Complement p := Monoid.Coprod.inl tau
  set c : Complement p := Monoid.Coprod.inr c0
  have ha : t ^ m ∈ N := N.pow_index_mem t
  have hb : (c * t * c⁻¹) ^ m ∈ N := N.pow_index_mem _
  have hcomm := congrArg ρ (hNc _ ha _ hb)
  rw [map_mul, map_mul, map_pow, map_pow, map_mul, map_mul, map_inv, ρt, ρc, conj_base,
    ← map_pow, ← map_pow, base_mul, base_mul] at hcomm
  have := congrFun (congrArg RegularWreathProduct.left hcomm) c0
  simp only [baseHom, MonoidHom.coe_mk, OneHom.coe_mk, Pi.mul_apply, Pi.pow_apply,
    inv_mul_cancel, f1, fc] at this
  exact not_comm m hidx this

end O14z

theorem OMA.solution : type_of% @OMA.S_mo_395170.main := by
  intro p hp
  haveI : NeZero p := ⟨by omega⟩
  refine ⟨⟨O14z.isoW p⟩, ?_, ?_⟩
  · intro h
    by_contra hne
    exact O14z.not_iso p (by omega) h
  · rintro rfl
    exact ⟨O14z.iso1⟩
