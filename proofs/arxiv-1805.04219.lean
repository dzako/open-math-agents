import OMAStatements.S_arxiv_1805_04219
import Mathlib

namespace OMA.P_arxiv_1805_04219
open OMA.S_arxiv_1805_04219

universe u
variable {L : Type*} [Lattice L] [BoundedOrder L] [Finite L] {X : Type u}

def toEq (d : Ultra L X) : EqFamily L X where
  rel a := ⟨fun x y => d.dist x y ≤ a,
    ⟨fun x => by rw [(d.zero_iff x x).2 rfl]; exact bot_le,
     fun h => by rwa [d.symm],
     fun h1 h2 => le_trans (d.triangle _ _ _) (sup_le h1 h2)⟩⟩
  meet_rel a b := Setoid.ext fun x y => by
    rw [Setoid.inf_iff_and]; exact le_inf_iff
  bot_rel := Setoid.ext fun x y => by
    rw [Setoid.bot_def]; exact le_bot_iff.trans (d.zero_iff x y)
  top_rel := Setoid.ext fun x y => by
    rw [Setoid.top_def]; exact iff_of_true le_top trivial

theorem toEq_rel (d : Ultra L X) (a : L) (x y : X) : (toEq d).rel a x y ↔ d.dist x y ≤ a :=
  Iff.rfl

noncomputable def dd (R : EqFamily L X) (x y : X) : L := by
  classical
  letI := Fintype.ofFinite L
  exact (Finset.univ.filter (fun a => R.rel a x y)).inf id

theorem rel_mono (R : EqFamily L X) {a b : L} (h : a ≤ b) {x y : X} (hr : R.rel a x y) :
    R.rel b x y := by
  have : R.rel a = R.rel a ⊓ R.rel b := by rw [← R.meet_rel, inf_eq_left.mpr h]
  rw [this, Setoid.inf_iff_and] at hr
  exact hr.2

theorem rel_dd (R : EqFamily L X) (x y : X) : R.rel (dd R x y) x y := by
  classical
  letI := Fintype.ofFinite L
  unfold dd
  convert (Finset.inf_induction (p := fun a => R.rel a x y)
    (s := Finset.univ.filter (fun a => R.rel a x y)) (f := id) ?_ ?_ ?_)
  · rw [R.top_rel, Setoid.top_def]; trivial
  · intro a ha b hb
    rw [R.meet_rel, Setoid.inf_iff_and]; exact ⟨ha, hb⟩
  · intro b hb
    exact (Finset.mem_filter.mp hb).2

theorem rel_iff (R : EqFamily L X) (a : L) (x y : X) : R.rel a x y ↔ dd R x y ≤ a := by
  constructor
  · intro h
    classical
    letI := Fintype.ofFinite L
    unfold dd
    exact Finset.inf_le (s := Finset.univ.filter (fun a => R.rel a x y)) (f := id) (Finset.mem_filter.mpr ⟨Finset.mem_univ a, h⟩)
  · intro h
    exact rel_mono R h (rel_dd R x y)

noncomputable def toUltra (R : EqFamily L X) : Ultra L X where
  dist := dd R
  zero_iff x y := by
    constructor
    · intro h
      have := rel_dd R x y
      rw [h, R.bot_rel, Setoid.bot_def] at this <;> exact this
    · intro h
      subst h
      apply le_antisymm _ bot_le
      rw [← rel_iff] <;> exact (R.rel _).iseqv.refl x
  symm x y := by
    apply le_antisymm
    · rw [← rel_iff]; exact (R.rel _).iseqv.symm (rel_dd R y x)
    · rw [← rel_iff]; exact (R.rel _).iseqv.symm (rel_dd R x y)
  triangle x y z := by
    rw [← rel_iff]
    exact (R.rel _).iseqv.trans (rel_mono R le_sup_left (rel_dd R x y))
      (rel_mono R le_sup_right (rel_dd R y z))

theorem dd_toEq (d : Ultra L X) (x y : X) : dd (toEq d) x y = d.dist x y := by
  apply le_antisymm
  · rw [← rel_iff, toEq_rel]
  · have := rel_dd (toEq d) x y
    rwa [toEq_rel] at this

noncomputable def equiv (X : Type u) : Ultra L X ≃ EqFamily L X where
  toFun := toEq
  invFun := toUltra
  left_inv d := by
    obtain ⟨dist, h1, h2, h3⟩ := d
    have : dd (toEq ⟨dist, h1, h2, h3⟩) = dist := by
      funext x y; exact dd_toEq _ x y
    simp only [toUltra]
    congr
  right_inv R := by
    obtain ⟨rel, h1, h2, h3⟩ := R
    have : (fun a => (toEq (toUltra ⟨rel, h1, h2, h3⟩)).rel a) = rel := by
      funext a
      apply Setoid.ext
      intro x y
      rw [toEq_rel]
      exact (rel_iff ⟨rel, h1, h2, h3⟩ a x y).symm
    simp only [toEq] at this ⊢
    congr

end OMA.P_arxiv_1805_04219

open OMA.S_arxiv_1805_04219 OMA.P_arxiv_1805_04219 in
theorem OMA.solution : type_of% @OMA.S_arxiv_1805_04219.main := by
  intro L _ _ _
  refine ⟨fun X => equiv X, fun X d a x y => Iff.rfl, ?_⟩
  intro X Y d d' S f
  show _ ↔ Function.Injective f ∧ ∀ (a : L) (x y : S), d.dist x y ≤ a ↔ d'.dist (f x) (f y) ≤ a
  constructor
  · intro h
    refine ⟨fun x y hxy => ?_, fun a x y => by rw [h]⟩
    have h0 : d'.dist (f x) (f y) = ⊥ := (d'.zero_iff _ _).2 hxy
    rw [h] at h0
    exact Subtype.ext ((d.zero_iff _ _).1 h0)
  · rintro ⟨-, h⟩ x y
    apply le_antisymm
    · exact (h _ x y).1 le_rfl
    · exact (h _ x y).2 le_rfl
