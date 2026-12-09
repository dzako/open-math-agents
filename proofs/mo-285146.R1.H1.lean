import OMAReductions.R_mo_285146_R1

-- Step mo-285146.R1.H1: hypothesis H1 of reduction mo-285146.R1
-- Credit: @lennyRug

/-! Noetherian induction on ideals. For an ideal `I`, either `R ⧸ I` has only the trivial
idempotents, or an idempotent of `R ⧸ I` other than `0` and `1` lifts to `e` with `e * e - e ∈ I`,
and then `J₁ = I ⊔ (e)` and `J₂ = I ⊔ (1 - e)` are comaximal, strictly larger than `I`, and meet
in `I`. So every ideal is a finite intersection of pairwise comaximal ideals with connected
quotients, and the Chinese remainder theorem applied to `I = ⊥` gives the decomposition. -/

namespace OMA.MO285146H1

/-- The quotient by `J` has only the trivial idempotents. -/
def Conn {R : Type} [CommRing R] (J : Ideal R) : Prop :=
  ∀ x : R ⧸ J, x * x = x → x = 0 ∨ x = 1

/-- `I` is a finite intersection of pairwise comaximal ideals with connected quotients. -/
def Dec {R : Type} [CommRing R] (I : Ideal R) : Prop :=
  ∃ (n : ℕ) (f : Fin n → Ideal R), Pairwise (Function.onFun IsCoprime f) ∧ (⨅ i, f i) = I ∧ ∀ i, Conn (f i)

lemma combine {R : Type} [CommRing R] (I J1 J2 : Ideal R) (cop : J1 ⊔ J2 = ⊤)
    (inter : J1 ⊓ J2 = I) (h1 : Dec J1) (h2 : Dec J2) : Dec I := by
  obtain ⟨n1, f1, p1, i1, c1⟩ := h1
  obtain ⟨n2, f2, p2, i2, c2⟩ := h2
  have a1 : ∀ i, J1 ≤ f1 i := fun i => by rw [← i1]; exact iInf_le f1 i
  have a2 : ∀ j, J2 ≤ f2 j := fun j => by rw [← i2]; exact iInf_le f2 j
  have hp : Pairwise (Function.onFun IsCoprime (Fin.append f1 f2)) := by
    intro a b hab
    show IsCoprime (Fin.append f1 f2 a) (Fin.append f1 f2 b)
    induction a using Fin.addCases with
    | left i =>
      induction b using Fin.addCases with
      | left i' =>
        rw [Fin.append_left, Fin.append_left]
        exact p1 (fun h => hab (by rw [h]))
      | right j =>
        rw [Fin.append_left, Fin.append_right, Ideal.isCoprime_iff_sup_eq]
        exact eq_top_iff.mpr (by rw [← cop]; exact sup_le_sup (a1 i) (a2 j))
    | right j =>
      induction b using Fin.addCases with
      | left i =>
        rw [Fin.append_right, Fin.append_left, Ideal.isCoprime_iff_sup_eq]
        exact eq_top_iff.mpr (by rw [← cop, sup_comm]; exact sup_le_sup (a2 j) (a1 i))
      | right j' =>
        rw [Fin.append_right, Fin.append_right]
        exact p2 (fun h => hab (by rw [h]))
  have hi : (⨅ k, Fin.append f1 f2 k) = I := by
    rw [← inter, ← i1, ← i2]
    apply le_antisymm
    · refine le_inf (le_iInf fun i => ?_) (le_iInf fun j => ?_)
      · have := iInf_le (Fin.append f1 f2) (Fin.castAdd n2 i)
        rwa [Fin.append_left] at this
      · have := iInf_le (Fin.append f1 f2) (Fin.natAdd n1 j)
        rwa [Fin.append_right] at this
    · refine le_iInf fun k => ?_
      induction k using Fin.addCases with
      | left i =>
        rw [Fin.append_left]
        exact inf_le_left.trans (iInf_le f1 i)
      | right j =>
        rw [Fin.append_right]
        exact inf_le_right.trans (iInf_le f2 j)
  have hc : ∀ k, Conn (Fin.append f1 f2 k) := by
    intro k
    induction k using Fin.addCases with
    | left i =>
      rw [Fin.append_left]
      exact c1 i
    | right j =>
      rw [Fin.append_right]
      exact c2 j
  exact ⟨n1 + n2, Fin.append f1 f2, hp, hi, hc⟩

lemma idem_split {R : Type} [CommRing R] (I : Ideal R) (e : R) (he : e * e - e ∈ I) :
    (I ⊔ Ideal.span {e}) ⊔ (I ⊔ Ideal.span {1 - e}) = ⊤ ∧
      (I ⊔ Ideal.span {e}) ⊓ (I ⊔ Ideal.span {1 - e}) = I := by
  constructor
  · rw [Ideal.eq_top_iff_one]
    have h : e + (1 - e) ∈ (I ⊔ Ideal.span {e}) ⊔ (I ⊔ Ideal.span {1 - e}) := Ideal.add_mem _
      (Ideal.mem_sup_left (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton e))))
      (Ideal.mem_sup_right (Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton (1 - e)))))
    have h1 : e + (1 - e) = 1 := by ring
    rw [h1] at h
    exact h
  · apply le_antisymm
    · intro x hx
      obtain ⟨h1, h2⟩ := Submodule.mem_inf.mp hx
      obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp h1
      obtain ⟨c, rfl⟩ := Ideal.mem_span_singleton'.mp hb
      obtain ⟨a', ha', b', hb', h'⟩ := Submodule.mem_sup.mp h2
      obtain ⟨c', rfl⟩ := Ideal.mem_span_singleton'.mp hb'
      have k1 : (a + c * e) * (1 - e) ∈ I := by
        have h : (a + c * e) * (1 - e) = a * (1 - e) - c * (e * e - e) := by ring
        rw [h]
        exact I.sub_mem (I.mul_mem_right _ ha) (I.mul_mem_left _ he)
      have k2 : (a + c * e) * e ∈ I := by
        rw [← h']
        have h : (a' + c' * (1 - e)) * e = a' * e - c' * (e * e - e) := by ring
        rw [h]
        exact I.sub_mem (I.mul_mem_right _ ha') (I.mul_mem_left _ he)
      have h : a + c * e = (a + c * e) * e + (a + c * e) * (1 - e) := by ring
      rw [h]
      exact I.add_mem k2 k1
    · exact le_inf le_sup_left le_sup_left

theorem dec_all {R : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R) : Dec I := by
  refine IsNoetherian.induction (P := fun I : Ideal R => Dec I) (fun I ih => ?_) I
  by_cases hc : Conn I
  · have hp : Pairwise (Function.onFun IsCoprime (fun _ : Fin 1 => I)) := by
      intro a b hab
      exact absurd (Subsingleton.elim a b) hab
    have hi : (⨅ _ : Fin 1, I) = I := iInf_const
    exact ⟨1, fun _ => I, hp, hi, fun _ => hc⟩
  · unfold Conn at hc
    push_neg at hc
    obtain ⟨x, hx, hx0, hx1⟩ := hc
    obtain ⟨e, rfl⟩ := Ideal.Quotient.mk_surjective x
    have he : e * e - e ∈ I := by
      rw [← Ideal.Quotient.eq, map_mul]
      exact hx
    have he0 : e ∉ I := fun h => hx0 (Ideal.Quotient.eq_zero_iff_mem.mpr h)
    have he1 : 1 - e ∉ I := fun h =>
      hx1 ((Ideal.Quotient.eq.mpr h).symm.trans (map_one _))
    obtain ⟨cop, inter⟩ := idem_split I e he
    have l1 : I < I ⊔ Ideal.span {e} := by
      refine lt_of_le_of_ne le_sup_left (fun h => he0 ?_)
      rw [h]
      exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton e))
    have l2 : I < I ⊔ Ideal.span {1 - e} := by
      refine lt_of_le_of_ne le_sup_left (fun h => he1 ?_)
      rw [h]
      exact Ideal.mem_sup_right (Ideal.subset_span (Set.mem_singleton (1 - e)))
    exact combine I _ _ cop inter (ih _ l1) (ih _ l2)

end OMA.MO285146H1

open OMA.MO285146H1 in
theorem OMA.solution : OMA.R_mo_285146_R1.H1 := by
  intro R _ _
  obtain ⟨n, f, pw, hinf, conn⟩ := dec_all (⊥ : Ideal R)
  exact ⟨n, fun i => R ⧸ f i, fun i => inferInstance, fun i => inferInstance,
    (RingEquiv.quotientBot R).symm.trans
      ((Ideal.quotEquivOfEq hinf.symm).trans (Ideal.quotientInfRingEquivPiQuotient f pw)),
    fun i x hx => conn i x hx⟩
