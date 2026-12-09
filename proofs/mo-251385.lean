import OMAStatements.S_mo_251385
import Mathlib

namespace OMA.P251385
open OMA.S_mo_251385

variable {A B : Type*} [DistribLattice A] [Order.Coframe B]

lemma extend_mono (f : SupHom A B) {x y : WithBot A} (h : x ≤ y) : extend f x ≤ extend f y := by
  have : extend f y = extend f x ⊔ extend f y := by rw [← map_sup, sup_eq_right.mpr h]
  rw [this]; exact le_sup_left

@[simp] lemma extend_bot (f : SupHom A B) : extend f ⊥ = ⊥ := rfl
@[simp] lemma extend_coe (f : SupHom A B) (a : A) : extend f a = f a := rfl

lemma extend_sup (f g : SupHom A B) (x : WithBot A) :
    extend (f ⊔ g) x = extend f x ⊔ extend g x := by
  induction x using WithBot.recBotCoe with
  | bot => simp
  | coe a => simp [SupHom.sup_apply]

lemma meet_le (f g : SupHom A B) (a : A) (p q : WithBot A) (h : p ⊔ q = (a : WithBot A)) :
    meetValue f g a ≤ extend f p ⊔ extend g q :=
  iInf_le_of_le (⟨(p, q), h⟩ : Decomposition a) le_rfl

lemma le_meet (f g : SupHom A B) (a : A) (c : B)
    (h : ∀ p q : WithBot A, p ⊔ q = (a : WithBot A) → c ≤ extend f p ⊔ extend g q) :
    c ≤ meetValue f g a :=
  le_iInf fun d => h d.val.1 d.val.2 d.property

lemma meet_sup_le (f g : SupHom A B) (a b : A) :
    meetValue f g a ⊔ meetValue f g b ≤ meetValue f g (a ⊔ b) := by
  apply le_meet
  intro p q hpq
  have key : ∀ c : A, c ≤ a ⊔ b → meetValue f g c ≤ extend f p ⊔ extend g q := by
    intro c hc
    have hd : p ⊓ (c : WithBot A) ⊔ q ⊓ (c : WithBot A) = (c : WithBot A) := by
      rw [← inf_sup_right, hpq]
      exact inf_eq_right.mpr (WithBot.coe_le_coe.mpr hc)
    exact (meet_le f g c _ _ hd).trans
      (sup_le_sup (extend_mono f inf_le_left) (extend_mono g inf_le_left))
  exact sup_le (key a le_sup_left) (key b le_sup_right)

lemma le_meet_sup (f g : SupHom A B) (a b : A) :
    meetValue f g (a ⊔ b) ≤ meetValue f g a ⊔ meetValue f g b := by
  unfold meetValue
  rw [iInf_sup_eq]
  refine le_iInf fun d1 => ?_
  rw [sup_iInf_eq]
  refine le_iInf fun d2 => ?_
  obtain ⟨⟨p1, q1⟩, h1⟩ := d1
  obtain ⟨⟨p2, q2⟩, h2⟩ := d2
  dsimp only at h1 h2 ⊢
  have hd : (p1 ⊔ p2) ⊔ (q1 ⊔ q2) = ((a ⊔ b : A) : WithBot A) := by
    rw [WithBot.coe_sup, ← h1, ← h2]; ac_rfl
  refine (iInf_le_of_le (⟨(_, _), hd⟩ : Decomposition (a ⊔ b)) le_rfl).trans (le_of_eq ?_)
  simp only [map_sup]
  ac_rfl

noncomputable def meetHom (f g : SupHom A B) : SupHom A B where
  toFun := meetValue f g
  map_sup' a b := le_antisymm (le_meet_sup f g a b) (meet_sup_le f g a b)

end OMA.P251385

open OMA.P251385 OMA.S_mo_251385 in
theorem OMA.solution : type_of% @OMA.S_mo_251385.main := by
  intro A B _ _
  refine ⟨meetHom, fun f g a => rfl, fun f g => ⟨⟨?_, ?_⟩, ?_⟩, fun f g h => ?_⟩
  · intro a
    have := meet_le f g a (a : WithBot A) ⊥ (by simp)
    simp only [extend_coe, extend_bot, sup_bot_eq] at this
    exact this
  · intro a
    have := meet_le f g a ⊥ (a : WithBot A) (by simp)
    simp only [extend_coe, extend_bot, bot_sup_eq] at this
    exact this
  · rintro k ⟨hkf, hkg⟩ a
    apply le_meet
    intro p q hpq
    have : k a = extend k p ⊔ extend k q := by
      rw [← map_sup, hpq]; rfl
    rw [this]
    have hle : ∀ (F : SupHom A B), k ≤ F → ∀ x : WithBot A, extend k x ≤ extend F x := by
      intro F hF x
      induction x using WithBot.recBotCoe with
      | bot => simp
      | coe a => exact hF a
    exact sup_le_sup (hle f hkf p) (hle g hkg q)
  · ext a
    change h a ⊔ meetValue f g a = meetValue (h ⊔ f) (h ⊔ g) a
    unfold meetValue
    rw [sup_iInf_eq]
    refine iInf_congr fun d => ?_
    rw [extend_sup, extend_sup]
    have : h a = extend h d.val.1 ⊔ extend h d.val.2 := by
      rw [← map_sup, d.property]; rfl
    rw [this]
    ac_rfl
