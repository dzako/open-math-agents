import OMAStatements.S_mo_375597

-- Problem: Outer automorphism group of posets
-- Upstream: formal-conjectures statements/mo-375597.lean:0 (declaration OMA.S_mo_375597.main)
-- Credit: @ACabrejas (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

namespace OMA.M_mo_375597

inductive Butterfly : Type
  | x0 | x1 | y0 | y1
  deriving DecidableEq

instance : Fintype Butterfly where
  elems := {.x0, .x1, .y0, .y1}
  complete x := by cases x <;> simp

def Butterfly.le (a b : Butterfly) : Prop :=
  a = b ∨ ((a = .x0 ∨ a = .x1) ∧ (b = .y0 ∨ b = .y1))

instance : DecidableRel Butterfly.le :=
  fun a b => inferInstanceAs (Decidable (a = b ∨ ((a = .x0 ∨ a = .x1) ∧ (b = .y0 ∨ b = .y1))))

instance : PartialOrder Butterfly where
  le := Butterfly.le
  le_refl _ := Or.inl rfl
  le_trans a b c hab hbc := by
    cases a <;> cases b <;> cases c <;> simp_all [Butterfly.le]
  le_antisymm a b hab hba := by
    cases a <;> cases b <;> simp_all [Butterfly.le]

noncomputable instance : LocallyFiniteOrder Butterfly := by
  classical exact Fintype.toLocallyFiniteOrder

lemma butterfly_connected : OMA.S_mo_375597.PosetConnected Butterfly := by
  have h00 : Butterfly.x0 ≤ Butterfly.y0 := Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
  have h01 : Butterfly.x0 ≤ Butterfly.y1 := Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
  have h10 : Butterfly.x1 ≤ Butterfly.y0 := Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
  have step : ∀ {s t : Butterfly}, (s ≤ t ∨ t ≤ s) →
      Relation.ReflTransGen (fun u v : Butterfly => u ≤ v ∨ v ≤ u) s t :=
    fun h => Relation.ReflTransGen.single h
  have to_x0 : ∀ a : Butterfly,
      Relation.ReflTransGen (fun s t : Butterfly => s ≤ t ∨ t ≤ s) a .x0 := by
    intro a
    cases a
    · exact .refl
    · exact (step (Or.inl h10)).tail (Or.inr h00)
    · exact step (Or.inr h00)
    · exact step (Or.inr h01)
  have from_x0 : ∀ b : Butterfly,
      Relation.ReflTransGen (fun s t : Butterfly => s ≤ t ∨ t ≤ s) .x0 b := by
    intro b
    cases b
    · exact .refl
    · exact (step (Or.inl h00)).tail (Or.inr h10)
    · exact step (Or.inl h00)
    · exact step (Or.inl h01)
  intro a b
  exact (to_x0 a).trans (from_x0 b)

noncomputable def twistFun (ν : ℚˣ) (f : IncidenceAlgebra ℚ Butterfly) :
    IncidenceAlgebra ℚ Butterfly where
  toFun a b := if a = .x0 ∧ b = .y0 then (ν : ℚ) * f a b else f a b
  eq_zero_of_not_le' a b hnot := by
    split_ifs with h
    · exfalso
      apply hnot
      rw [h.1, h.2]
      exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
    · exact f.eq_zero_of_not_le' hnot

@[simp]
lemma twistFun_apply (ν : ℚˣ) (f : IncidenceAlgebra ℚ Butterfly) (a b : Butterfly) :
    twistFun ν f a b = if a = .x0 ∧ b = .y0 then (ν : ℚ) * f a b else f a b :=
  rfl

lemma twistFun_comp (ν₁ ν₂ : ℚˣ) (f : IncidenceAlgebra ℚ Butterfly) :
    twistFun ν₁ (twistFun ν₂ f) = twistFun (ν₁ * ν₂) f := by
  ext a b
  simp only [twistFun_apply, Units.val_mul]
  split_ifs <;> ring

lemma twistFun_one (f : IncidenceAlgebra ℚ Butterfly) :
    twistFun 1 f = f := by
  ext a b
  simp [twistFun_apply]

noncomputable def twist (ν : ℚˣ) :
    IncidenceAlgebra ℚ Butterfly ≃ₐ[ℚ] IncidenceAlgebra ℚ Butterfly where
  toFun := twistFun ν
  invFun := twistFun ν⁻¹
  left_inv f := by rw [twistFun_comp, inv_mul_cancel, twistFun_one]
  right_inv f := by rw [twistFun_comp, mul_inv_cancel, twistFun_one]
  map_mul' f g := by
    ext a b
    simp only [twistFun_apply, IncidenceAlgebra.mul_apply]
    by_cases hxy : a = .x0 ∧ b = .y0
    · rcases hxy with ⟨rfl, rfl⟩
      have hIcc : Finset.Icc Butterfly.x0 Butterfly.y0 = {.x0, .y0} := by
        ext z
        simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_singleton]
        cases z <;> simp [LE.le, Butterfly.le]
      rw [if_pos ⟨rfl, rfl⟩, hIcc, Finset.sum_pair (by decide)]
      rw [Finset.sum_pair (by decide)]
      simp [twistFun_apply]
      ring
    · rw [if_neg hxy]
      refine Finset.sum_congr rfl fun x hx => ?_
      rw [Finset.mem_Icc] at hx
      have h1 : ¬(a = .x0 ∧ x = .y0) := by
        rintro ⟨rfl, rfl⟩
        apply hxy
        refine ⟨rfl, ?_⟩
        cases b <;> simp_all [LE.le, Butterfly.le]
      have h2 : ¬(x = .x0 ∧ b = .y0) := by
        rintro ⟨rfl, rfl⟩
        apply hxy
        refine ⟨?_, rfl⟩
        cases a <;> simp_all [LE.le, Butterfly.le]
      simp [h1, h2]
  map_add' f g := by
    ext a b
    simp only [twistFun_apply, IncidenceAlgebra.add_apply]
    split_ifs <;> ring
  commutes' c := by
    ext a b _
    rw [Algebra.algebraMap_eq_smul_one]
    simp only [twistFun_apply, IncidenceAlgebra.constSMul_apply, IncidenceAlgebra.one_apply,
      smul_eq_mul]
    split_ifs with h1 h2
    · exfalso
      have : Butterfly.x0 = Butterfly.y0 := h1.1.symm.trans (h2.trans h1.2)
      exact absurd this (by decide)
    · simp
    · rfl
    · rfl

noncomputable def edgeInd (a b : Butterfly) (h : a ≤ b) : IncidenceAlgebra ℚ Butterfly where
  toFun s t := if s = a ∧ t = b then 1 else 0
  eq_zero_of_not_le' s t hnot := by
    split_ifs with heq
    · exfalso
      apply hnot
      rw [heq.1, heq.2]
      exact h
    · rfl

lemma mul_edgeInd_apply (u : IncidenceAlgebra ℚ Butterfly) (a b : Butterfly) (h : a ≤ b) :
    (u * edgeInd a b h) a b = u a a := by
  rw [IncidenceAlgebra.mul_apply]
  have ha : a ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨le_rfl, h⟩
  rw [Finset.sum_eq_single a]
  · simp [edgeInd]
  · intro x _ hxa
    simp [edgeInd, hxa]
  · intro hna
    exact absurd ha hna

lemma edgeInd_mul_apply (u : IncidenceAlgebra ℚ Butterfly) (a b : Butterfly) (h : a ≤ b) :
    (edgeInd a b h * u) a b = u b b := by
  rw [IncidenceAlgebra.mul_apply]
  have hb : b ∈ Finset.Icc a b := Finset.mem_Icc.mpr ⟨h, le_rfl⟩
  rw [Finset.sum_eq_single b]
  · simp [edgeInd]
  · intro x _ hxb
    simp [edgeInd, hxb]
  · intro hnb
    exact absurd hb hnb

lemma twist_edgeInd_mul_apply (ν : ℚˣ) (u : IncidenceAlgebra ℚ Butterfly) (h00 : Butterfly.x0 ≤ Butterfly.y0) :
    (twist ν (edgeInd .x0 .y0 h00) * u) .x0 .y0 = (ν : ℚ) * u .y0 .y0 := by
  rw [IncidenceAlgebra.mul_apply]
  have hy0 : Butterfly.y0 ∈ Finset.Icc Butterfly.x0 Butterfly.y0 :=
    Finset.mem_Icc.mpr ⟨h00, le_rfl⟩
  rw [Finset.sum_eq_single Butterfly.y0]
  · simp [twist, twistFun_apply, edgeInd]
  · intro x _ hxy
    simp [twist, twistFun_apply, edgeInd, hxy]
  · intro hny
    exact absurd hy0 hny

lemma twist_edgeInd_of_ne (ν : ℚˣ) (a b : Butterfly) (h : a ≤ b)
    (hne : ¬(a = .x0 ∧ b = .y0)) :
    twist ν (edgeInd a b h) = edgeInd a b h := by
  ext s t _
  change twistFun ν (edgeInd a b h) s t = edgeInd a b h s t
  rw [twistFun_apply]
  split_ifs with h1
  · have hzero : edgeInd a b h s t = 0 := by
      simp only [edgeInd, IncidenceAlgebra.coe_mk, ite_eq_right_iff, one_ne_zero, imp_false]
      intro heq
      exact hne ⟨heq.1.symm.trans h1.1, heq.2.symm.trans h1.2⟩
    rw [hzero, mul_zero]
  · rfl

lemma twist_eq_inner_imp (ν : ℚˣ)
    (h : twist ν ∈
      (MulSemiringAction.toAlgAut (ConjAct (IncidenceAlgebra ℚ Butterfly)ˣ) ℚ
        (IncidenceAlgebra ℚ Butterfly)).range) :
    ν = 1 := by
  rcases h with ⟨g, hg⟩
  set u : (IncidenceAlgebra ℚ Butterfly)ˣ := ConjAct.ofConjAct g
  have hconj : ∀ f : IncidenceAlgebra ℚ Butterfly,
      (u : IncidenceAlgebra ℚ Butterfly) * f * ((u⁻¹ : (IncidenceAlgebra ℚ Butterfly)ˣ) :
        IncidenceAlgebra ℚ Butterfly) = twist ν f := by
    intro f
    have hfg := congr_arg (fun φ => φ f) hg
    simpa [MulSemiringAction.toAlgAut_apply, ConjAct.units_smul_def, u] using hfg
  have hcomm : ∀ f : IncidenceAlgebra ℚ Butterfly,
      (u : IncidenceAlgebra ℚ Butterfly) * f =
        twist ν f * (u : IncidenceAlgebra ℚ Butterfly) := by
    intro f
    calc
      (u : IncidenceAlgebra ℚ Butterfly) * f
          = (u : IncidenceAlgebra ℚ Butterfly) * f *
              (((u⁻¹ : (IncidenceAlgebra ℚ Butterfly)ˣ) : IncidenceAlgebra ℚ Butterfly) *
                (u : IncidenceAlgebra ℚ Butterfly)) := by
            simp [← Units.val_mul]
      _ = ((u : IncidenceAlgebra ℚ Butterfly) * f *
              ((u⁻¹ : (IncidenceAlgebra ℚ Butterfly)ˣ) : IncidenceAlgebra ℚ Butterfly)) *
              (u : IncidenceAlgebra ℚ Butterfly) := by
            simp [mul_assoc]
      _ = twist ν f * (u : IncidenceAlgebra ℚ Butterfly) := by rw [hconj f]
  have h00 : Butterfly.x0 ≤ Butterfly.y0 := Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
  have h01 : Butterfly.x0 ≤ Butterfly.y1 := Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
  have h10 : Butterfly.x1 ≤ Butterfly.y0 := Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
  have h11 : Butterfly.x1 ≤ Butterfly.y1 := Or.inr ⟨Or.inr rfl, Or.inr rfl⟩
  have eq00 : (u : IncidenceAlgebra ℚ Butterfly) .x0 .x0 =
      (ν : ℚ) * (u : IncidenceAlgebra ℚ Butterfly) .y0 .y0 := by
    have := congr_arg (fun m => m .x0 .y0) (hcomm (edgeInd .x0 .y0 h00))
    rw [mul_edgeInd_apply, twist_edgeInd_mul_apply] at this
    exact this
  have eq01 : (u : IncidenceAlgebra ℚ Butterfly) .x0 .x0 =
      (u : IncidenceAlgebra ℚ Butterfly) .y1 .y1 := by
    have := congr_arg (fun m => m .x0 .y1) (hcomm (edgeInd .x0 .y1 h01))
    rw [mul_edgeInd_apply, twist_edgeInd_of_ne _ _ _ _ (by decide), edgeInd_mul_apply] at this
    exact this
  have eq10 : (u : IncidenceAlgebra ℚ Butterfly) .x1 .x1 =
      (u : IncidenceAlgebra ℚ Butterfly) .y0 .y0 := by
    have := congr_arg (fun m => m .x1 .y0) (hcomm (edgeInd .x1 .y0 h10))
    rw [mul_edgeInd_apply, twist_edgeInd_of_ne _ _ _ _ (by decide), edgeInd_mul_apply] at this
    exact this
  have eq11 : (u : IncidenceAlgebra ℚ Butterfly) .x1 .x1 =
      (u : IncidenceAlgebra ℚ Butterfly) .y1 .y1 := by
    have := congr_arg (fun m => m .x1 .y1) (hcomm (edgeInd .x1 .y1 h11))
    rw [mul_edgeInd_apply, twist_edgeInd_of_ne _ _ _ _ (by decide), edgeInd_mul_apply] at this
    exact this
  have hne : (u : IncidenceAlgebra ℚ Butterfly) .y0 .y0 ≠ 0 := by
    intro hzero
    have hmul : ((u : IncidenceAlgebra ℚ Butterfly) *
        ((u⁻¹ : (IncidenceAlgebra ℚ Butterfly)ˣ) : IncidenceAlgebra ℚ Butterfly)) .y0 .y0 = 1 := by
      rw [← Units.val_mul, mul_inv_cancel, Units.val_one]
      simp [IncidenceAlgebra.one_apply]
    rw [IncidenceAlgebra.mul_apply, Finset.Icc_self, Finset.sum_singleton, hzero,
      zero_mul] at hmul
    norm_num at hmul
  have hchain : (ν : ℚ) * (u : IncidenceAlgebra ℚ Butterfly) .y0 .y0 =
      (u : IncidenceAlgebra ℚ Butterfly) .y0 .y0 := by
    calc
      (ν : ℚ) * (u : IncidenceAlgebra ℚ Butterfly) .y0 .y0
          = (u : IncidenceAlgebra ℚ Butterfly) .x0 .x0 := eq00.symm
      _ = (u : IncidenceAlgebra ℚ Butterfly) .y1 .y1 := eq01
      _ = (u : IncidenceAlgebra ℚ Butterfly) .x1 .x1 := eq11.symm
      _ = (u : IncidenceAlgebra ℚ Butterfly) .y0 .y0 := eq10
  have hval : (ν : ℚ) = 1 := by
    apply mul_right_cancel₀ hne
    rw [hchain, one_mul]
  exact Units.ext hval

lemma twist_inv (ν : ℚˣ) : (twist ν)⁻¹ = twist ν⁻¹ := by
  ext f a b
  rfl

lemma twist_mul (ν₁ ν₂ : ℚˣ) : twist ν₁ * twist ν₂ = twist (ν₁ * ν₂) := by
  ext f a b
  rw [AlgEquiv.mul_apply]
  exact congr_arg (fun g => g a b) (twistFun_comp ν₁ ν₂ f)

end OMA.M_mo_375597

theorem OMA.solution : type_of% @OMA.S_mo_375597.main := by
  refine ⟨OMA.M_mo_375597.Butterfly, inferInstance, inferInstance, inferInstance, inferInstance,
    OMA.M_mo_375597.butterfly_connected, ℚ, inferInstance, ?_⟩
  let u2 : ℚˣ := Units.mk0 (2 : ℚ) (by norm_num)
  refine Infinite.of_injective
    (fun n : ℕ => QuotientGroup.mk (OMA.M_mo_375597.twist (u2 ^ n))) ?_
  intro m n hmn
  rw [QuotientGroup.eq] at hmn
  rw [OMA.M_mo_375597.twist_inv, OMA.M_mo_375597.twist_mul] at hmn
  have h1 := OMA.M_mo_375597.twist_eq_inner_imp _ hmn
  have h3 : u2 ^ n = u2 ^ m := (inv_mul_eq_one.mp h1).symm
  have h4 : (2 : ℚ) ^ n = (2 : ℚ) ^ m := by
    simpa [u2] using congr_arg (fun x : ℚˣ => (x : ℚ)) h3
  have hinj : Function.Injective (fun k : ℕ => (2 : ℚ) ^ k) :=
    StrictMono.injective (pow_right_strictMono₀ (by norm_num : (1 : ℚ) < 2))
  exact (hinj h4).symm
