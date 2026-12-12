import OMAStatements.S_mo_356284

noncomputable section

namespace GraphSearch

open OMA.S_mo_356284

variable {k K : Type} [Field k] [Field K] [Algebra k K]
  {N M n s h D : ℕ}

lemma extend_eval (b : Fin n → K) (z : K) (p : MvPolynomial (Option (Fin n)) k) :
    (MvPolynomial.optionEquivLeft k _ p).eval₂
      (MvPolynomial.aeval b).toRingHom z =
    MvPolynomial.aeval (fun t => Option.elim t z b) p := by
  induction p using MvPolynomial.induction_on with
  | C a => simp [MvPolynomial.optionEquivLeft_C]
  | add p q hp hq => simp only [map_add, Polynomial.eval₂_add, hp, hq]
  | mul_X p i hp =>
    rw [map_mul, Polynomial.eval₂_mul, hp, map_mul]
    cases i <;> simp [
      MvPolynomial.optionEquivLeft_X_some, MvPolynomial.optionEquivLeft_X_none]

lemma forward (E : R k N →ₐ[k] K) (b : Fin n → R k N) (x : R k N)
    (p : Polynomial (R k n)) :
    E (p.eval₂ (MvPolynomial.aeval b).toRingHom x) =
    p.eval₂ (MvPolynomial.aeval (E ∘ b)).toRingHom (E x) := by
  have he : E.toRingHom.comp (MvPolynomial.aeval (R := k) b).toRingHom =
      (MvPolynomial.aeval (R := k) (E ∘ b)).toRingHom := by
    exact congrArg AlgHom.toRingHom (MvPolynomial.comp_aeval b E)
  exact (Polynomial.hom_eval₂ p _ E.toRingHom x).trans (by rw [he]; rfl)

lemma get_one (E : R k N →ₐ[k] K) (G : Fin h → R k N) (b : Fin n → R k N) (x : R k N)
    (he : Ideal.span (Set.range G) = RingHom.ker E)
    (hd : ∀ z : Option (Fin n) → K, ¬ AlgebraicIndependent k z) :
    ∃ (p : Polynomial (R k n)) (q : Fin h → R k N), p ≠ 0 ∧
      p.eval₂ (MvPolynomial.aeval b).toRingHom x = ∑ a, q a * G a := by
  have bad := hd (fun t => Option.elim t (E x) (E ∘ b))
  rw [algebraicIndependent_iff] at bad
  push Not at bad
  obtain ⟨p,hp,hne⟩ := bad
  let f := MvPolynomial.optionEquivLeft k _ p
  have hf : f.eval₂ (MvPolynomial.aeval b).toRingHom x ∈ Ideal.span (Set.range G) := by
    rw [he, RingHom.mem_ker, forward, extend_eval]
    exact hp
  obtain ⟨q,hq⟩ := Ideal.mem_span_range_iff_exists_fun.mp hf
  exact ⟨f,q,(map_ne_zero_iff _ (MvPolynomial.optionEquivLeft k (Fin n)).injective).mpr hne,hq.symm⟩

variable {E : R k N →ₐ[k] K} {G : Fin h → R k N} {y : Fin M → R k N}
  {x : R k N} {B : Fin s → Fin n → Fin M} {P : Fin s → Polynomial (R k n)}
  {H : Fin s → Fin h → R k N}

lemma cutoff (P : Fin s → Polynomial (R k n)) (H : Fin s → Fin h → R k N) :
    ∃ D : ℕ, ∀ i, (P i).natDegree ≤ D ∧ (∀ j, ((P i).coeff j).totalDegree ≤ D) ∧
      (∀ a, (H i a).totalDegree ≤ D) := by
  let d (i : Fin s) := max (P i).natDegree (max
    ((P i).support.sup fun j => ((P i).coeff j).totalDegree)
    (Finset.univ.sup fun a => (H i a).totalDegree))
  refine ⟨Finset.univ.sup d, fun i => ?_⟩
  have hi := Finset.le_sup (f := d) (Finset.mem_univ i)
  unfold d at hi
  simp only [max_le_iff] at hi
  refine ⟨hi.1,fun j => ?_,fun a => (Finset.le_sup (Finset.mem_univ a)).trans hi.2.2⟩
  by_cases hj : j ∈ (P i).support
  · exact (Finset.le_sup hj).trans hi.2.1
  · rw [Polynomial.notMem_support_iff.mp hj]
    simp

lemma size (hs : System G y x B D P H) (i : Fin s) :
    ((P i).map (MvPolynomial.rename (B i)).toRingHom *
      Polynomial.X ^ (i.val * (D+1))).natDegree < (i.val+1)*(D+1) := by
  apply lt_of_le_of_lt (Polynomial.natDegree_mul_le.trans
    (Nat.add_le_add (Polynomial.natDegree_map_le.trans (hs i).2.1)
      (Polynomial.natDegree_X_pow_le _)))
  rw [Nat.add_mul, one_mul]
  omega

lemma block_coeff (hs : System G y x B D P H) (i : Fin s) (j : ℕ) (hj : j ≤ D) :
    (assemble B D P).coeff (j + i.val * (D+1)) =
      MvPolynomial.rename (B i) ((P i).coeff j) := by
  rw [assemble, Polynomial.finsetSum_coeff, Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
  · rw [Polynomial.coeff_mul_X_pow, Polynomial.coeff_map]
    rfl
  intro t _ hti
  rcases lt_or_gt_of_ne hti with ht | ht
  · apply Polynomial.coeff_eq_zero_of_natDegree_lt
    exact (size hs t).trans_le ((Nat.mul_le_mul_right _ (show t.val+1 ≤ i.val from ht)).trans
      (Nat.le_add_left _ _))
  · rw [Polynomial.coeff_mul_X_pow', if_neg]
    have hb := Nat.mul_le_mul_right (D+1) (show i.val+1 ≤ t.val from ht)
    rw [Nat.add_mul, one_mul] at hb
    omega

lemma coeff_size (hs : System G y x B D P H) (j : ℕ) :
    ((assemble B D P).coeff j).totalDegree ≤ D := by
  rw [assemble, Polynomial.finsetSum_coeff]
  apply MvPolynomial.totalDegree_finsetSum_le
  intro i _
  rw [Polynomial.coeff_mul_X_pow']
  split
  · rw [Polynomial.coeff_map]
    exact (MvPolynomial.totalDegree_rename_le _ _).trans ((hs i).2.2.1 _)
  · simp

lemma survives (hs : System G y x B D P H)
    (hi : ∃ i, AlgebraicIndependent k ((E ∘ y) ∘ B i)) :
    (assemble B D P).map (MvPolynomial.aeval (E ∘ y)).toRingHom ≠ 0 := by
  obtain ⟨i,hi⟩ := hi
  intro he
  have hc := congrArg (fun p : Polynomial K =>
    p.coeff ((P i).natDegree + i.val * (D+1))) he
  simp only [Polynomial.coeff_map, block_coeff hs i _ (hs i).2.1, Polynomial.coeff_zero,
    AlgHom.toRingHom_eq_coe, AlgHom.coe_toRingHom, MvPolynomial.aeval_rename] at hc
  exact (hs i).1 (Polynomial.leadingCoeff_eq_zero.mp
    (hi.eq_zero_of_aeval_eq_zero _ hc))

lemma vanishes (hs : System G y x B D P H)
    (he : Ideal.span (Set.range G) = RingHom.ker E) :
    ((assemble B D P).map (MvPolynomial.aeval (E ∘ y)).toRingHom).eval (E x) = 0 := by
  rw [Polynomial.eval_map, assemble, Polynomial.eval₂_finsetSum]
  apply Finset.sum_eq_zero
  intro i _
  rw [Polynomial.eval₂_mul, Polynomial.eval₂_map]
  apply mul_eq_zero_of_left
  have ha : (MvPolynomial.aeval (R := k) (E ∘ y)).toRingHom.comp
      (MvPolynomial.rename (R := k) (B i)).toRingHom =
      (MvPolynomial.aeval (R := k) (E ∘ (y ∘ B i))).toRingHom :=
    RingHom.ext fun p => MvPolynomial.aeval_rename _ _ p
  rw [ha, ← forward, (hs i).2.2.2.2]
  apply RingHom.mem_ker.mp
  rw [← he]
  exact Ideal.mem_span_range_iff_exists_fun.mpr ⟨H i,rfl⟩

end GraphSearch

open GraphSearch OMA.S_mo_356284

theorem OMA.solution : type_of% @OMA.S_mo_356284.main := by
  intro k K _ _ _ N M n s h E G y x B he hd hi
  constructor
  · choose P H hp using fun i => get_one E G (y ∘ B i) x he hd
    obtain ⟨D,hD⟩ := cutoff P H
    exact ⟨D,P,H,fun i => ⟨(hp i).1,(hD i).1,(hD i).2.1,(hD i).2.2,(hp i).2⟩⟩
  intro D P H hs
  have hn := survives hs hi
  have hz := vanishes hs he
  refine ⟨?_,coeff_size hs,hn,?_,hz⟩
  · obtain ⟨i,_⟩ := hi
    have hpos : 0 < s * (D+1) := Nat.mul_pos (Nat.zero_lt_of_lt i.isLt) (Nat.succ_pos D)
    apply lt_of_le_of_lt (b := s * (D+1) - 1) _ (by omega)
    apply Polynomial.natDegree_sum_le_of_forall_le
    intro t _
    have ht := (size hs t).trans_le (Nat.mul_le_mul_right (D+1) t.isLt)
    omega
  · apply Nat.pos_of_ne_zero
    intro heq
    have hc := Polynomial.eq_C_of_natDegree_eq_zero heq
    rw [hc, Polynomial.eval_C] at hz
    exact hn (hc.trans (by rw [hz, Polynomial.C_0]))
