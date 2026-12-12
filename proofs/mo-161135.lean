import OMAStatements.S_mo_161135

/-!
It suffices to use one variable over the rational function field in
characteristic two. Frobenius preserves all finite arithmetic observations,
and on any finite set of names agrees with a relabelling. But the radical
of (X² - t) does not commute with this coefficient embedding.

For the related classical issue of extracting p-th roots and
Seidenberg's condition (P), see Michael Kalkbrener, Algorithmic
properties of polynomial rings. Here the obstruction is proved
directly for finite observations in a single fixed field.
-/

namespace RadicalObstruction
open OMA.S_mo_161135 Polynomial

noncomputable section

private lemma extend_on {T : Type} (g : T → T) (hg : Function.Injective g)
    (S : Finset T) : ∃ f : Equiv.Perm T, ∀ x ∈ S, f x = g x := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨Equiv.refl _, by simp⟩
  | @insert x S hx ih =>
    obtain ⟨p,hp⟩ := ih
    refine ⟨p.trans (Equiv.swap (p x) (g x)), ?_⟩
    intro y hy
    simp only [Equiv.trans_apply]
    rcases Finset.mem_insert.mp hy with rfl | hy
    · exact Equiv.swap_apply_left _ _
    have hne : y ≠ x := fun h => hx (h ▸ hy)
    rw [Equiv.swap_apply_of_ne_of_ne (p.injective.ne hne)
      (by rw [hp y hy]; exact hg.ne hne), hp y hy]

private lemma preserves {T : Type} [Field T] (g : T →+* T)
    (S : Finset T) (f : Equiv.Perm T) (hf : ∀ x ∈ S, f x = g x) :
    Agree (Equiv.refl T) f S := by
  constructor
  · intro x hx
    rw [hf x hx]
    simp only [Equiv.refl_apply]
    exact ⟨⟨fun h => h ▸ map_zero g, fun h => g.injective (h.trans (map_zero g).symm)⟩,
      ⟨fun h => h ▸ map_one g, fun h => g.injective (h.trans (map_one g).symm)⟩⟩
  · intro x hx y hy z hz
    rw [hf x hx, hf y hy, hf z hz, ← map_add g, ← map_mul g]
    exact ⟨g.injective.eq_iff.symm, g.injective.eq_iff.symm⟩

private abbrev K := RatFunc (ZMod 2)
private abbrev t : K := RatFunc.X
private abbrev φ : K →+* K := frobenius K 2
private abbrev e : Equiv.Perm K := Equiv.refl K
private abbrev E := MvPolynomial.uniqueAlgEquiv K (Fin 1)
private def readPoly (f : Equiv.Perm K) (p : Code K 1) := E (decode f p)
private def gen (f : Equiv.Perm K) (L : List (Code K 1)) :=
  Ideal.span (readPoly f '' {p | p ∈ L})

private lemma transport (f : Equiv.Perm K) (L : List (Code K 1)) :
    Ideal.map E.toRingHom (generated f L) = gen f L := by
  unfold generated gen
  rw [Ideal.map_span, Set.image_image]
  rfl

private lemma transfer (f : Equiv.Perm K) (L B : List (Code K 1))
    (h : generated f B = (generated f L).radical) :
    gen f B = (gen f L).radical := by
  rw [← transport, h, ← transport]
  apply Ideal.map_radical_of_surjective (show Function.Surjective E.toRingHom from E.surjective)
  have hk : RingHom.ker E.toRingHom = ⊥ :=
    (RingHom.injective_iff_ker_eq_bot _).mp E.injective
  rw [hk]
  exact bot_le

private lemma apply_map (f : Equiv.Perm K) (p : Code K 1)
    (h : ∀ x ∈ p, f x.1 = φ x.1) :
    readPoly f p = (readPoly e p).map φ := by
  induction p with
  | nil => simp [readPoly, decode]
  | cons x xs ih =>
    have h₁ := h x (List.mem_cons_self ..)
    have h₂ := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    unfold readPoly decode at h₂ ⊢
    simp only [List.map_cons, List.sum_cons, map_add, MvPolynomial.uniqueAlgEquiv_monomial,
      Polynomial.map_add, Polynomial.map_monomial, h₁, h₂, e, Equiv.refl_apply]

private def input : List (Code K 1) := [[(1,Finsupp.single 0 2),(-t,0)]]
private def P : K[X] := X^2 - C t
private def U : K[X] := X - C t

private lemma input_gen (f : Equiv.Perm K) (h1 : f 1 = 1) :
    gen f input = Ideal.span ({X^2 + C (f (-t))} : Set K[X]) := by
  have he : readPoly f [(1,Finsupp.single 0 2),(-t,0)] = X^2 + C (f (-t)) := by
    simp [readPoly, decode, h1]
  simp [gen, input, he]

private lemma irreducible_P : Irreducible P := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [P,natDegree_X_pow_sub_C]
    decide
  intro x hx
  have h : x^2 = t := by simpa [IsRoot, P, sub_eq_zero] using hx
  have hn : x ≠ 0 := by
    intro hz
    exact RatFunc.X_ne_zero (show t = 0 by rw [← h, hz]; simp)
  have hd := congrArg RatFunc.intDegree h
  rw [sq, RatFunc.intDegree_mul hn hn, RatFunc.intDegree_X] at hd
  omega

private lemma mapped : P.map φ = U^2 := by
  rw [P,U,Polynomial.map_sub,Polynomial.map_pow,Polynomial.map_X,Polynomial.map_C,
    sub_pow_char, ← map_pow]
  rfl

private lemma impossible : ¬ (U^2 ∣ U) := by
  intro h
  have d := natDegree_le_of_dvd h (show U ≠ 0 from (monic_X_sub_C t).ne_zero)
  rw [natDegree_pow, U, natDegree_X_sub_C] at d
  omega

theorem obstruction : ¬ (∃ A : Equiv.Perm K → List (Code K 1) → List (Code K 1),
    (∀ e L, ∃ S : Finset K, ∀ f, Agree e f S → A e L = A f L) ∧
    ∀ e L, generated e (A e L) = (generated e L).radical) := by
  classical
  rintro ⟨A,hfin,hcorrect⟩
  let B := A e input
  obtain ⟨S,hS⟩ := hfin e input
  let names := (B.flatten.map Prod.fst).toFinset
  obtain ⟨f,hf⟩ := extend_on φ φ.injective (insert 1 (insert (-t) (S ∪ names)))
  have ha : Agree e f S := preserves φ S f (fun x hx => hf x (by simp [hx]))
  have h1 : f 1 = 1 := (hf 1 (by simp)).trans (map_one φ)
  have ht : f (-t) = -(t^2) := (hf _ (by simp)).trans (map_neg φ t)
  have base : gen e input = Ideal.span ({P} : Set K[X]) := by
    rw [input_gen e rfl]
    simp [P,e,sub_eq_add_neg]
  have hs : gen f input = Ideal.span ({U^2} : Set K[X]) := by
    rw [input_gen f h1, ht, ← mapped, P, Polynomial.map_sub, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_C, map_neg, sub_eq_add_neg]
    rfl
  have good : gen e B = Ideal.span ({P} : Set K[X]) := by
    have hp := (Ideal.span_singleton_prime irreducible_P.ne_zero).mpr irreducible_P.prime
    exact (transfer e input B (hcorrect e input)).trans (by rw [base,hp.radical])
  have all : gen f B ≤ Ideal.span ({U^2} : Set K[X]) := by
    apply Ideal.span_le.mpr
    rintro _ ⟨p,hp,rfl⟩
    have hm : readPoly e p ∈ gen e B := Ideal.subset_span ⟨p,hp,rfl⟩
    rw [good, Ideal.mem_span_singleton] at hm
    have hfm := Polynomial.map_dvd φ hm
    rw [mapped] at hfm
    change readPoly f p ∈ Ideal.span ({U^2} : Set K[X])
    rw [Ideal.mem_span_singleton, apply_map f p]
    · exact hfm
    intro x hx
    have mem : x.1 ∈ names := List.mem_toFinset.mpr (List.mem_map.mpr
      ⟨x, List.mem_flatten.mpr ⟨p,hp,hx⟩, rfl⟩)
    exact hf _ (by simp [mem])
  have good' : gen f B = (gen f input).radical := by
    apply transfer
    unfold B
    rw [hS f ha]
    exact hcorrect f input
  have hu : U ∈ gen f B := by
    rw [good', hs]
    exact ⟨2, Ideal.subset_span (by simp)⟩
  exact impossible (Ideal.mem_span_singleton.mp (all hu))

end
end RadicalObstruction

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_161135.main) := by
  intro h
  exact RadicalObstruction.obstruction (h (RatFunc (ZMod 2)) 1)
