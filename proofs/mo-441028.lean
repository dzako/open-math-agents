import OMAStatements.S_mo_441028
-- Adapted from @xor2k, PR #146539.

namespace OMA.P_mo_441028

open MvPolynomial OMA.S_mo_441028

variable {m : ℕ}

lemma memK_iff (p x : Poly m) : x ∈ Ideal.span {p} ↔ ∃ t, x = p * t := by
  rw [Ideal.mem_span_singleton']
  constructor
  · rintro ⟨t, rfl⟩; exact ⟨t, by ring⟩
  · rintro ⟨t, rfl⟩; exact ⟨t, by ring⟩

lemma scalarMod_iff (p a : Poly m) : scalarMod p a ↔ ∃ c : ℂ, a - C c ∈ Ideal.span {p} := by
  unfold scalarMod
  simp only [Ideal.Quotient.eq]

lemma prod_iff (p a b : Poly m) :
    (Ideal.Quotient.mk (Ideal.span {p}) (q m) =
      Ideal.Quotient.mk _ a * Ideal.Quotient.mk _ b) ↔ q m - a * b ∈ Ideal.span {p} := by
  rw [← map_mul, Ideal.Quotient.eq]

lemma compK {p : Poly m} {D : ℕ} (hp : p.IsHomogeneous D) (x : Poly m) :
    x ∈ Ideal.span {p} ↔ ∀ n, homogeneousComponent n x ∈ Ideal.span {p} := by
  let _ := MvPolynomial.gradedAlgebra (σ := Fin m ⊕ Fin m) (R := ℂ)
  refine mem_iff_homogeneousComponent_mem (Ideal.homogeneous_span _ _ ?_) x
  intro y hy
  rw [Set.mem_singleton_iff] at hy
  subst hy
  exact ⟨D, hp⟩

lemma compMul (a b : Poly m) (N : ℕ) :
    homogeneousComponent N (a * b) = ∑ i ∈ Finset.range (a.totalDegree + 1),
      ∑ j ∈ Finset.range (b.totalDegree + 1),
        if i + j = N then homogeneousComponent i a * homogeneousComponent j b else 0 := by
  conv_lhs => rw [← sum_homogeneousComponent a, ← sum_homogeneousComponent b]
  rw [Finset.sum_mul_sum, map_sum]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [map_sum]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [homogeneousComponent_of_mem (((homogeneousComponent_isHomogeneous i a).mul
    (homogeneousComponent_isHomogeneous j b)))]
  by_cases h : i + j = N
  · simp [h]
  · rw [if_neg (Ne.symm h), if_neg h]

lemma q_hom : (q m).IsHomogeneous 2 := by
  unfold q
  apply IsHomogeneous.sum
  intro i _
  exact (isHomogeneous_X ℂ _).mul (isHomogeneous_X ℂ _)

lemma hc_q (n : ℕ) : homogeneousComponent n (q m) = if n = 2 then q m else 0 :=
  homogeneousComponent_of_mem q_hom

lemma hc_big (a : Poly m) (i : ℕ) (h : a.totalDegree < i) : homogeneousComponent i a = 0 :=
  homogeneousComponent_eq_zero i a h

/-- top component not in K -/
lemma top (K : Ideal (Poly m)) (a : Poly m) (ha : a ∉ K)
    (hK : ∀ x, x ∈ K ↔ ∀ n, homogeneousComponent n x ∈ K) :
    ∃ I, homogeneousComponent I a ∉ K ∧ ∀ i, I < i → homogeneousComponent i a ∈ K := by
  classical
  have hne : ((Finset.range (a.totalDegree + 1)).filter (fun i => homogeneousComponent i a ∉ K)).Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at h
    apply ha
    rw [hK]
    intro n
    by_cases hn : n < a.totalDegree + 1
    · exact not_not.1 (h (Finset.mem_range.2 hn))
    · rw [hc_big a n (by omega)]; exact K.zero_mem
  refine ⟨_, (Finset.mem_filter.1 (Finset.max'_mem _ hne)).2, fun i hi => ?_⟩
  by_contra h
  by_cases hn : i < a.totalDegree + 1
  · have hm : i ∈ (Finset.range (a.totalDegree + 1)).filter (fun i => homogeneousComponent i a ∉ K) :=
      Finset.mem_filter.2 ⟨Finset.mem_range.2 hn, h⟩
    have := Finset.le_max' _ i hm
    omega
  · exact h (by rw [hc_big a i (by omega)]; exact K.zero_mem)

lemma reduce (K : Ideal (Poly m)) (hK : ∀ x, x ∈ K ↔ ∀ n, homogeneousComponent n x ∈ K) (a : Poly m) (I : ℕ)
    (h : ∀ n, n ≠ I → homogeneousComponent n a ∈ K) : a - homogeneousComponent I a ∈ K := by
  rw [hK]
  intro n
  rw [map_sub, homogeneousComponent_of_mem (homogeneousComponent_isHomogeneous I a)]
  by_cases hn : n = I
  · subst hn; simp [K.zero_mem]
  · rw [if_neg hn, sub_zero]; exact h n hn

/-- the key graded-domain argument -/
lemma key (K : Ideal (Poly m)) [hP : K.IsPrime] (hK : ∀ x, x ∈ K ↔ ∀ n, homogeneousComponent n x ∈ K)
    (a b : Poly m) (hab : q m - a * b ∈ K)
    (ha : ∀ c : ℂ, a - C c ∉ K) (hb : ∀ c : ℂ, b - C c ∉ K) :
    a - homogeneousComponent 1 a ∈ K ∧ b - homogeneousComponent 1 b ∈ K ∧ homogeneousComponent 1 a ∉ K ∧ homogeneousComponent 1 b ∉ K := by
  have ha0 : a ∉ K := fun h => ha 0 (by simpa using h)
  have hb0 : b ∉ K := fun h => hb 0 (by simpa using h)
  obtain ⟨I, hI, hIa⟩ := top K a ha0 hK
  obtain ⟨J, hJ, hJb⟩ := top K b hb0 hK
  set π := Ideal.Quotient.mk K
  have z : ∀ x, x ∈ K ↔ π x = 0 := fun x => (Ideal.Quotient.eq_zero_iff_mem).symm
  have hq : ∀ n, π (homogeneousComponent n (q m)) = π (homogeneousComponent n (a * b)) := by
    intro n
    rw [← sub_eq_zero, ← map_sub, ← map_sub, ← z]
    exact (hK _).1 hab n
  have hIa' : ∀ i, I < i → π (homogeneousComponent i a) = 0 := fun i hi => (z _).1 (hIa i hi)
  have hJb' : ∀ j, J < j → π (homogeneousComponent j b) = 0 := fun j hj => (z _).1 (hJb j hj)
  have hIn : π (homogeneousComponent I a) ≠ 0 := fun h => hI ((z _).2 h)
  have hJn : π (homogeneousComponent J b) ≠ 0 := fun h => hJ ((z _).2 h)
  have hcomp : ∀ N, π (homogeneousComponent N (a * b)) = ∑ i ∈ Finset.range (a.totalDegree + 1),
      ∑ j ∈ Finset.range (b.totalDegree + 1),
        if i + j = N then π (homogeneousComponent i a) * π (homogeneousComponent j b) else 0 := by
    intro N
    rw [compMul, map_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [map_sum]
    refine Finset.sum_congr rfl (fun j _ => ?_)
    split_ifs <;> simp
  have hdegI : I ≤ a.totalDegree := by
    by_contra h; exact hI (by rw [hc_big a I (by omega)]; exact K.zero_mem)
  have hdegJ : J ≤ b.totalDegree := by
    by_contra h; exact hJ (by rw [hc_big b J (by omega)]; exact K.zero_mem)
  have htop : π (homogeneousComponent (I + J) (a * b)) = π (homogeneousComponent I a) * π (homogeneousComponent J b) := by
    rw [hcomp, Finset.sum_eq_single I, Finset.sum_eq_single J]
    · simp
    · intro j _ hj
      rw [if_neg (by omega)]
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    · intro i _ hi
      refine Finset.sum_eq_zero (fun j _ => ?_)
      split_ifs with hij
      · rcases lt_or_gt_of_ne hi with h | h
        · rw [hJb' j (by omega), mul_zero]
        · rw [hIa' i h, zero_mul]
      · rfl
    · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
  have hIJ : I + J = 2 := by
    by_contra h
    have := hq (I + J)
    rw [hc_q, if_neg h, map_zero, htop] at this
    exact mul_ne_zero hIn hJn this.symm
  have hred : ∀ (x : Poly m) (I : ℕ), (∀ n, n ≠ I → homogeneousComponent n x ∈ K) → x - homogeneousComponent I x ∈ K :=
    fun x I h => reduce K hK x I h
  -- cases
  rcases (by omega : I = 0 ∨ (I = 1 ∧ J = 1) ∨ J = 0) with h0 | ⟨h1, h1'⟩ | h0
  · exfalso
    subst h0
    apply ha (coeff 0 a)
    rw [← homogeneousComponent_zero]
    exact hred a 0 (fun n hn => hIa n (by omega))
  · subst h1; subst h1'
    have e0 : π (homogeneousComponent 0 a) * π (homogeneousComponent 0 b) = 0 := by
      have := hq 0
      rw [hc_q, if_neg (by norm_num), map_zero, hcomp, Finset.sum_eq_single 0,
        Finset.sum_eq_single 0] at this
      · simpa using this.symm
      · intro j _ hj; rw [if_neg (by omega)]
      · simp
      · intro i _ hi
        refine Finset.sum_eq_zero (fun j _ => ?_)
        rw [if_neg (by omega)]
      · simp
    have e1 : π (homogeneousComponent 0 a) * π (homogeneousComponent 1 b) + π (homogeneousComponent 1 a) * π (homogeneousComponent 0 b) = 0 := by
      have := hq 1
      rw [hc_q, if_neg (by norm_num), map_zero, hcomp] at this
      rw [this]
      have hda : 1 ≤ a.totalDegree := hdegI
      have hdb : 1 ≤ b.totalDegree := hdegJ
      rw [Finset.sum_eq_add 0 1 (by norm_num)]
      · rw [Finset.sum_eq_single 1, Finset.sum_eq_single 0]
        · simp
        · intro j _ hj; rw [if_neg (by omega)]
        · simp
        · intro j _ hj; rw [if_neg (by omega)]
        · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
      · intro i _ hi
        refine Finset.sum_eq_zero (fun j _ => ?_)
        split_ifs with hij
        · exfalso; omega
        · rfl
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
      · intro h; exact absurd (Finset.mem_range.2 (by omega)) h
    have both : π (homogeneousComponent 0 a) = 0 ∧ π (homogeneousComponent 0 b) = 0 := by
      rcases mul_eq_zero.1 e0 with h | h
      · rw [h, zero_mul, zero_add] at e1
        exact ⟨h, (mul_eq_zero.1 e1).resolve_left hIn⟩
      · rw [h, mul_zero, add_zero] at e1
        exact ⟨(mul_eq_zero.1 e1).resolve_right hJn, h⟩
    refine ⟨hred a 1 (fun n hn => ?_), hred b 1 (fun n hn => ?_), hI, hJ⟩
    · rcases (by omega : n = 0 ∨ 1 < n) with h | h
      · subst h; exact (z _).2 both.1
      · exact hIa n h
    · rcases (by omega : n = 0 ∨ 1 < n) with h | h
      · subst h; exact (z _).2 both.2
      · exact hJb n h
  · exfalso
    subst h0
    apply hb (coeff 0 b)
    rw [← homogeneousComponent_zero]
    exact hred b 0 (fun n hn => hJb n (by omega))

lemma prime_of_irr {p : Poly m} (hp : Irreducible p) : (Ideal.span {p}).IsPrime :=
  (Ideal.span_singleton_prime hp.ne_zero).2 hp.prime

/-- q is not a product of two linear forms when m is at least 2 -/
lemma q_not_prod (hm : 2 ≤ m) (A B : Poly m) (hA : A.IsHomogeneous 1)
    (hB : B.IsHomogeneous 1) : q m ≠ A * B := by
  have lin : ∀ L : Poly m, L.IsHomogeneous 1 → ∃ c : Fin m ⊕ Fin m → ℂ,
      L = ∑ k, c k • X k := by
    intro L hL
    have : L ∈ homogeneousSubmodule (Fin m ⊕ Fin m) ℂ 1 := hL
    rw [homogeneousSubmodule_one_eq_span_X, Submodule.mem_span_range_iff_exists_fun] at this
    obtain ⟨c, hcf⟩ := this
    exact ⟨c, hcf.symm⟩
  obtain ⟨α, rfl⟩ := lin A hA
  obtain ⟨β, rfl⟩ := lin B hB
  intro h
  have ev : ∀ x : Fin m ⊕ Fin m → ℂ,
      (∑ i : Fin m, x (.inl i) * x (.inr i)) = (∑ k, α k * x k) * (∑ k, β k * x k) := by
    intro x
    have := congrArg (eval x) h
    simpa [q, eval_sum, smul_eq_mul] using this
  classical
  let i0 : Fin m := ⟨0, by omega⟩
  let i1 : Fin m := ⟨1, by omega⟩
  have h01 : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  have h10 : i1 ≠ i0 := h01.symm
  have F : ∀ u0 v0 u1 v1 : ℂ, u0 * v0 + u1 * v1 =
      (u0 * α (.inl i0) + v0 * α (.inr i0) + u1 * α (.inl i1) + v1 * α (.inr i1)) *
      (u0 * β (.inl i0) + v0 * β (.inr i0) + u1 * β (.inl i1) + v1 * β (.inr i1)) := by
    intro u0 v0 u1 v1
    have := ev (u0 • Pi.single (.inl i0) 1 + v0 • Pi.single (.inr i0) 1 +
      u1 • Pi.single (.inl i1) 1 + v1 • Pi.single (.inr i1) 1)
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_apply, smul_eq_mul, mul_ite, mul_one,
      mul_zero, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, if_false, add_zero, zero_add,
      mul_add, add_mul, Finset.sum_add_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      if_true, ite_mul, zero_mul, Finset.sum_ite_eq, h01, h10] at this
    rw [this]; ring
  have h0 : α (.inl i0) * β (.inl i0) = 0 := by
    simpa using (F 1 0 0 0).symm
  have h1 : α (.inl i0) * β (.inr i0) + α (.inr i0) * β (.inl i0) = 1 := by
    linear_combination -F 1 1 0 0 + F 1 0 0 0 + F 0 1 0 0
  have h2 : α (.inl i1) * β (.inr i1) + α (.inr i1) * β (.inl i1) = 1 := by
    linear_combination -F 0 0 1 1 + F 0 0 1 0 + F 0 0 0 1
  have h3 : α (.inl i0) * β (.inl i1) + α (.inl i1) * β (.inl i0) = 0 := by
    linear_combination -F 1 0 1 0 + F 1 0 0 0 + F 0 0 1 0
  have h4 : α (.inl i0) * β (.inr i1) + α (.inr i1) * β (.inl i0) = 0 := by
    linear_combination -F 1 0 0 1 + F 1 0 0 0 + F 0 0 0 1
  rcases mul_eq_zero.mp h0 with h | h <;> simp [h, mul_eq_zero] at h1 h3 h4 <;>
    rcases h3 with h3 | h3 <;> rcases h4 with h4 | h4 <;> simp [h3, h4] at h1 h2

lemma low (p t : Poly m) (D : ℕ) (hp : p.IsHomogeneous D) (hp0 : p ≠ 0) (ht : t ≠ 0) :
    D + t.totalDegree = (p * t).totalDegree := by
  rw [totalDegree_mul_of_isDomain hp0 ht, hp.totalDegree hp0]

lemma scalarAt_of (p a : Poly m) (D : ℕ) (ha : a.totalDegree ≤ D) (hs : scalarMod p a) :
    scalarAt D p a := by
  obtain ⟨c, hcm⟩ := (scalarMod_iff _ _).1 hs
  obtain ⟨t, ht⟩ := (memK_iff _ _).1 hcm
  by_cases hp : p = 0
  · exact ⟨c, 0, by simp, by rw [ht, hp]; simp⟩
  by_cases ht0 : t = 0
  · exact ⟨c, 0, by simp, by rw [ht, ht0]⟩
  refine ⟨c, t, ?_, ht⟩
  have h1 := totalDegree_mul_of_isDomain hp ht0
  have h2 := totalDegree_sub a (C c)
  rw [totalDegree_C, ht, h1] at h2
  omega

lemma comb (K : Ideal (Poly m)) (a b A B : Poly m) (h1 : q m - a * b ∈ K) (h2 : a - A ∈ K)
    (h3 : b - B ∈ K) : q m - A * B ∈ K := by
  have e : q m - A * B = (q m - a * b) + (a - A) * b + A * (b - B) := by ring
  rw [e]
  exact K.add_mem (K.add_mem h1 (K.mul_mem_right _ h2)) (K.mul_mem_left _ h3)

theorem sol : type_of% @OMA.S_mo_441028.main := by
  intro m p
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro hpass D ⟨a, b, t, ha, hb, ht, heq, hna, hnb⟩
      rcases hpass a b ((prod_iff _ _ _).2 ((memK_iff _ _).2 ⟨t, heq⟩)) with hs | hs
      · exact hna (scalarAt_of p a D ha hs)
      · exact hnb (scalarAt_of p b D hb hs)
    · intro h
      by_contra hpass
      unfold passes at hpass
      push Not at hpass
      obtain ⟨a, b, hab, hna, hnb⟩ := hpass
      obtain ⟨t, ht⟩ := (memK_iff _ _).1 ((prod_iff _ _ _).1 hab)
      apply h (max a.totalDegree (max b.totalDegree t.totalDegree))
      refine ⟨a, b, t, le_max_left _ _, by omega, by omega, ht, ?_, ?_⟩
      · rintro ⟨c, t', _, e⟩
        exact hna ((scalarMod_iff _ _).2 ⟨c, (memK_iff _ _).2 ⟨t', e⟩⟩)
      · rintro ⟨c, t', _, e⟩
        exact hnb ((scalarMod_iff _ _).2 ⟨c, (memK_iff _ _).2 ⟨t', e⟩⟩)
  · intro hm D hD hhom hirr a b hab
    have hK := compK hhom
    have := prime_of_irr hirr
    by_contra hcon
    rw [not_or] at hcon
    have ha : ∀ c : ℂ, a - C c ∉ Ideal.span {p} :=
      fun c h => hcon.1 ((scalarMod_iff _ _).2 ⟨c, h⟩)
    have hb : ∀ c : ℂ, b - C c ∉ Ideal.span {p} :=
      fun c h => hcon.2 ((scalarMod_iff _ _).2 ⟨c, h⟩)
    obtain ⟨h1, h2, h3, h4⟩ := key _ hK a b ((prod_iff _ _ _).1 hab) ha hb
    have hx := comb _ a b _ _ ((prod_iff _ _ _).1 hab) h1 h2
    obtain ⟨t, ht⟩ := (memK_iff _ _).1 hx
    have hxh : (q m - homogeneousComponent 1 a * homogeneousComponent 1 b).IsHomogeneous 2 :=
      q_hom.sub ((homogeneousComponent_isHomogeneous 1 a).mul
        (homogeneousComponent_isHomogeneous 1 b))
    by_cases ht0 : t = 0
    · rw [ht0, mul_zero, sub_eq_zero] at ht
      exact q_not_prod hm _ _ (homogeneousComponent_isHomogeneous 1 a)
        (homogeneousComponent_isHomogeneous 1 b) ht
    · have e1 := low p t D hhom hirr.ne_zero ht0
      rw [← ht] at e1
      have hne : q m - homogeneousComponent 1 a * homogeneousComponent 1 b ≠ 0 := by
        rw [ht]; exact mul_ne_zero hirr.ne_zero ht0
      rw [hxh.totalDegree hne] at e1
      omega
  · intro hhom hirr hq0
    have hK := compK hhom
    have := prime_of_irr hirr
    constructor
    · intro hnp
      unfold passes at hnp
      push Not at hnp
      obtain ⟨a, b, hab, hna, hnb⟩ := hnp
      have ha : ∀ c : ℂ, a - C c ∉ Ideal.span {p} :=
        fun c h => hna ((scalarMod_iff _ _).2 ⟨c, h⟩)
      have hb : ∀ c : ℂ, b - C c ∉ Ideal.span {p} :=
        fun c h => hnb ((scalarMod_iff _ _).2 ⟨c, h⟩)
      obtain ⟨h1, h2, h3, h4⟩ := key _ hK a b ((prod_iff _ _ _).1 hab) ha hb
      have hx := comb _ a b _ _ ((prod_iff _ _ _).1 hab) h1 h2
      obtain ⟨t, ht⟩ := (memK_iff _ _).1 hx
      have hxh : (q m - homogeneousComponent 1 a * homogeneousComponent 1 b).IsHomogeneous 2 :=
        q_hom.sub ((homogeneousComponent_isHomogeneous 1 a).mul
          (homogeneousComponent_isHomogeneous 1 b))
      have htC : t = C (coeff 0 t) := by
        by_cases ht0 : t = 0
        · rw [ht0]; simp
        · have e1 := low p t 2 hhom hirr.ne_zero ht0
          rw [← ht] at e1
          have hne : q m - homogeneousComponent 1 a * homogeneousComponent 1 b ≠ 0 := by
            rw [ht]; exact mul_ne_zero hirr.ne_zero ht0
          rw [hxh.totalDegree hne] at e1
          exact totalDegree_eq_zero_iff_eq_C.1 (by omega)
      have hA0 : homogeneousComponent 1 a ≠ 0 := fun h => h3 (by rw [h]; exact Ideal.zero_mem _)
      have hB0 : homogeneousComponent 1 b ≠ 0 := fun h => h4 (by rw [h]; exact Ideal.zero_mem _)
      refine ⟨homogeneousComponent 1 a, homogeneousComponent 1 b, coeff 0 t,
        (homogeneousComponent_isHomogeneous 1 a).totalDegree hA0,
        (homogeneousComponent_isHomogeneous 1 b).totalDegree hB0, ?_⟩
      rw [htC] at ht
      linear_combination ht
    · rintro ⟨a, b, c, ha, hb, e⟩ hpass
      have notS : ∀ x : Poly m, x.totalDegree = 1 → ¬ scalarMod p x := by
        intro x hx hs
        obtain ⟨c', hc'⟩ := (scalarMod_iff _ _).1 hs
        obtain ⟨t, ht⟩ := (memK_iff _ _).1 hc'
        by_cases ht0 : t = 0
        · rw [ht0, mul_zero, sub_eq_zero] at ht
          rw [ht, totalDegree_C] at hx
          exact absurd hx (by norm_num)
        · have e1 := low p t 2 hhom hirr.ne_zero ht0
          have h2 := totalDegree_sub x (C c')
          rw [totalDegree_C, ht, ← e1, hx] at h2
          omega
      rcases hpass a b ((prod_iff _ _ _).2 ((memK_iff _ _).2 ⟨C c, by linear_combination e⟩))
        with hs | hs
      · exact notS a ha hs
      · exact notS b hb hs

end OMA.P_mo_441028

theorem OMA.solution : type_of% @OMA.S_mo_441028.main := OMA.P_mo_441028.sol
