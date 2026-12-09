import OMAStatements.S_mo_207083

/-!
# Proof of MathOverflow 207083

We refine the nonempty intersections `X ∩ P i` into a convex partition of `X` of cardinality `n`.
Since `X` is infinite and covered by the `n` cells `X ∩ P i`, at least one cell `C i₀` is infinite.
An infinite convex subset of `Fin 2 → ℝ` can be split recursively along whichever coordinate axis
has infinite image into any finite positive number of nonempty pairwise disjoint convex subsets,
allowing us to expand `{C i | (C i).Nonempty}` to exact cardinality `n`.
-/

namespace OMA.P_mo_207083

open Set

private lemma convex_halfspace_le (j : Fin 2) (c : ℝ) :
    Convex ℝ {x : Fin 2 → ℝ | x j ≤ c} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  change a * x j + b * y j ≤ c
  have hx' : x j ≤ c := hx
  have hy' : y j ≤ c := hy
  have hmul : a * x j + b * y j ≤ a * c + b * c :=
    add_le_add (mul_le_mul_of_nonneg_left hx' ha.le) (mul_le_mul_of_nonneg_left hy' hb.le)
  rw [← add_mul, hab, one_mul] at hmul
  exact hmul

private lemma convex_halfspace_lt (j : Fin 2) (c : ℝ) :
    Convex ℝ {x : Fin 2 → ℝ | c < x j} := by
  rw [convex_iff_forall_pos]
  intro x hx y hy a b ha hb hab
  change c < a * x j + b * y j
  have hx' : c < x j := hx
  have hy' : c < y j := hy
  have hmul : a * c + b * c < a * x j + b * y j :=
    add_lt_add (mul_lt_mul_of_pos_left hx' ha) (mul_lt_mul_of_pos_left hy' hb)
  rw [← add_mul, hab, one_mul] at hmul
  exact hmul

private lemma coord_infinite_of_infinite {S : Set (Fin 2 → ℝ)} (hS : S.Infinite) :
    ((fun x : Fin 2 → ℝ => x 0) '' S).Infinite ∨
      ((fun x : Fin 2 → ℝ => x 1) '' S).Infinite := by
  by_contra h
  push Not at h
  rcases h with ⟨h0, h1⟩
  let φ : (Fin 2 → ℝ) → ℝ × ℝ := fun x => (x 0, x 1)
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    ext i
    fin_cases i
    · exact congrArg Prod.fst hxy
    · exact congrArg Prod.snd hxy
  have himg : (φ '' S).Finite := by
    refine (h0.prod h1).subset ?_
    rintro z ⟨x, hx, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, ⟨x, hx, rfl⟩⟩
  exact hS (himg.of_finite_image hφ_inj.injOn)

private lemma split_infinite_convex_two {S : Set (Fin 2 → ℝ)}
    (hS_inf : S.Infinite) (hS_conv : Convex ℝ S) :
    ∃ S_inf S_fin : Set (Fin 2 → ℝ),
      S_inf.Infinite ∧ S_fin.Nonempty ∧ Convex ℝ S_inf ∧ Convex ℝ S_fin ∧
      Disjoint S_inf S_fin ∧ S_inf ∪ S_fin = S := by
  have hj : ∃ j : Fin 2, ((fun x : Fin 2 → ℝ => x j) '' S).Infinite := by
    rcases coord_infinite_of_infinite hS_inf with h0 | h1
    · exact ⟨0, h0⟩
    · exact ⟨1, h1⟩
  rcases hj with ⟨j, hT⟩
  rcases hT.nonempty with ⟨y₁, x₁, hx₁, hy₁⟩
  rcases (hT.sdiff (Set.finite_singleton y₁)).nonempty with ⟨y₂, ⟨x₂, hx₂, hy₂⟩, hne⟩
  have hne' : x₂ j ≠ x₁ j := by
    intro heq
    apply hne
    simp [← hy₁, ← hy₂, heq]
  let a : ℝ := min (x₁ j) (x₂ j)
  let b : ℝ := max (x₁ j) (x₂ j)
  have hab : a < b := by
    rcases lt_or_gt_of_ne hne' with hlt | hgt
    · dsimp [a, b]
      rw [min_eq_right hlt.le, max_eq_left hlt.le]
      exact hlt
    · dsimp [a, b]
      rw [min_eq_left hgt.le, max_eq_right hgt.le]
      exact hgt
  have ha_mem : ∃ u ∈ S, u j = a := by
    rcases le_total (x₁ j) (x₂ j) with hle | hle
    · exact ⟨x₁, hx₁, (min_eq_left hle).symm⟩
    · exact ⟨x₂, hx₂, (min_eq_right hle).symm⟩
  have hb_mem : ∃ v ∈ S, v j = b := by
    rcases le_total (x₁ j) (x₂ j) with hle | hle
    · exact ⟨x₂, hx₂, (max_eq_right hle).symm⟩
    · exact ⟨x₁, hx₁, (max_eq_left hle).symm⟩
  let A : Set (Fin 2 → ℝ) := S ∩ {x | x j ≤ a}
  let B : Set (Fin 2 → ℝ) := S ∩ {x | a < x j}
  have hA_ne : A.Nonempty := by
    rcases ha_mem with ⟨u, hu, hua⟩
    exact ⟨u, hu, by simp [hua]⟩
  have hB_ne : B.Nonempty := by
    rcases hb_mem with ⟨v, hv, hvb⟩
    exact ⟨v, hv, by simp [hvb, hab]⟩
  have hA_conv : Convex ℝ A := hS_conv.inter (convex_halfspace_le j a)
  have hB_conv : Convex ℝ B := hS_conv.inter (convex_halfspace_lt j a)
  have hAB_disj : Disjoint A B := by
    rw [Set.disjoint_left]
    intro x hxA hxB
    have h1 : x j ≤ a := hxA.2
    have h2 : a < x j := hxB.2
    exact not_le_of_gt h2 h1
  have hAB_union : A ∪ B = S := by
    ext x
    simp only [A, B, Set.mem_union, Set.mem_inter_iff]
    constructor
    · rintro (⟨hx, _⟩ | ⟨hx, _⟩) <;> exact hx
    · intro hx
      rcases le_or_gt (x j) a with hle | hgt
      · exact Or.inl ⟨hx, hle⟩
      · exact Or.inr ⟨hx, hgt⟩
  have h_inf_or : A.Infinite ∨ B.Infinite := by
    by_contra hnot
    push Not at hnot
    have hfin : S.Finite := by
      rw [← hAB_union]
      exact hnot.1.union hnot.2
    exact hS_inf hfin
  rcases h_inf_or with hA_inf | hB_inf
  · exact ⟨A, B, hA_inf, hB_ne, hA_conv, hB_conv, hAB_disj, hAB_union⟩
  · exact ⟨B, A, hB_inf, hA_ne, hB_conv, hA_conv, hAB_disj.symm, Set.union_comm A B ▸ hAB_union⟩

private lemma split_infinite_convex :
    ∀ (m : ℕ) (S : Set (Fin 2 → ℝ)), S.Infinite → Convex ℝ S →
      ∃ G : Finset (Set (Fin 2 → ℝ)),
        G.card = m + 1 ∧
        (∀ s ∈ G, s.Nonempty ∧ Convex ℝ s ∧ s ⊆ S) ∧
        (G : Set (Set (Fin 2 → ℝ))).PairwiseDisjoint id ∧
        ⋃₀ (G : Set (Set (Fin 2 → ℝ))) = S := by
  intro m
  induction m with
  | zero =>
    intro S hS_inf hS_conv
    refine ⟨{S}, rfl, ?_, ?_, ?_⟩
    · intro s hs
      rw [Finset.mem_singleton] at hs
      subst hs
      exact ⟨hS_inf.nonempty, hS_conv, Subset.rfl⟩
    · rw [Finset.coe_singleton]
      exact Set.pairwiseDisjoint_singleton S id
    · rw [Finset.coe_singleton, Set.sUnion_singleton]
  | succ m ih =>
    intro S hS_inf hS_conv
    rcases split_infinite_convex_two hS_inf hS_conv with
      ⟨S_inf, S_fin, hS_inf', hS_fin_ne, hS_inf_conv, hS_fin_conv, hdisj, hunion⟩
    rcases ih S_inf hS_inf' hS_inf_conv with ⟨G', hG'_card, hG'_mem, hG'_disj, hG'_union⟩
    have h_not_mem : S_fin ∉ G' := by
      intro hmem
      have hsub : S_fin ⊆ S_inf := (hG'_mem S_fin hmem).2.2
      rcases hS_fin_ne with ⟨x, hx⟩
      exact (Set.disjoint_left.1 hdisj) (hsub hx) hx
    refine ⟨insert S_fin G', ?_, ?_, ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem h_not_mem, hG'_card]
    · intro s hs
      rw [Finset.mem_insert] at hs
      rcases hs with rfl | hs'
      · refine ⟨hS_fin_ne, hS_fin_conv, ?_⟩
        rw [← hunion]
        exact Set.subset_union_right
      · rcases hG'_mem s hs' with ⟨hne, hconv, hsub⟩
        refine ⟨hne, hconv, hsub.trans ?_⟩
        rw [← hunion]
        exact Set.subset_union_left
    · intro s hs t ht hst
      rw [Finset.coe_insert, Set.mem_insert_iff] at hs ht
      rcases hs with rfl | hs' <;> rcases ht with rfl | ht'
      · exact absurd rfl hst
      · exact hdisj.symm.mono_right (hG'_mem t ht').2.2
      · exact hdisj.mono_left (hG'_mem s hs').2.2
      · exact hG'_disj hs' ht' hst
    · rw [Finset.coe_insert, Set.sUnion_insert, hG'_union, Set.union_comm, hunion]

end OMA.P_mo_207083

/-- Affirmative proof of `OMA.S_mo_207083.main` by partitioning an infinite intersection cell. -/
theorem OMA.solution : type_of% @OMA.S_mo_207083.main := by
  intro n X Y P hXinf hXconv hYconv hXY hP hPdisj hPunion
  classical
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exfalso
    have hYempty : Y = ∅ := by
      rw [← hPunion]
      simp
    have hXempty : X = ∅ := Set.subset_eq_empty hXY hYempty
    exact hXinf (hXempty ▸ Set.finite_empty)
  let C : Fin n → Set (Fin 2 → ℝ) := fun i => X ∩ P i
  have hC_conv : ∀ i, Convex ℝ (C i) := fun i => hXconv.inter (hP i).2
  have hC_disj : Pairwise (fun i j => Disjoint (C i) (C j)) :=
    fun i j hij => (hPdisj hij).mono Set.inter_subset_right Set.inter_subset_right
  have hC_union : (⋃ i, C i) = X := by
    ext x
    simp only [C, Set.mem_iUnion, Set.mem_inter_iff]
    constructor
    · rintro ⟨i, hx, _⟩
      exact hx
    · intro hx
      have hxY : x ∈ ⋃ i, P i := by
        rw [hPunion]
        exact hXY hx
      rcases Set.mem_iUnion.1 hxY with ⟨i, hi⟩
      exact ⟨i, hx, hi⟩
  have hC_inf : ∃ i₀ : Fin n, (C i₀).Infinite := by
    by_contra hnot
    push Not at hnot
    have hfin : (⋃ i, C i).Finite := Set.finite_iUnion hnot
    rw [hC_union] at hfin
    exact hXinf hfin
  rcases hC_inf with ⟨i₀, hi₀_inf⟩
  let I_ne : Finset (Fin n) := Finset.univ.filter fun i => (C i).Nonempty
  have hi₀_mem : i₀ ∈ I_ne := Finset.mem_filter.2 ⟨Finset.mem_univ i₀, hi₀_inf.nonempty⟩
  have hI_pos : 1 ≤ I_ne.card := Finset.card_pos.2 ⟨i₀, hi₀_mem⟩
  have hI_le : I_ne.card ≤ n := by
    simpa [Fintype.card_fin] using Finset.card_filter_le (Finset.univ : Finset (Fin n)) _
  let I_rest : Finset (Fin n) := I_ne.erase i₀
  have hI_rest_card : I_rest.card = I_ne.card - 1 := Finset.card_erase_of_mem hi₀_mem
  rcases OMA.P_mo_207083.split_infinite_convex (n - I_ne.card) (C i₀) hi₀_inf (hC_conv i₀) with
    ⟨G, hG_card, hG_mem, hG_disj, hG_union⟩
  let Q_rest : Finset (Set (Fin 2 → ℝ)) := I_rest.image C
  have hC_inj : (I_rest : Set (Fin n)).InjOn C := by
    intro i hi j hj hij
    have hi_ne : (C i).Nonempty := (Finset.mem_filter.1 (Finset.mem_of_mem_erase hi)).2
    by_contra hne
    rcases hi_ne with ⟨x, hx⟩
    have hx' : x ∈ C j := hij ▸ hx
    exact (Set.disjoint_left.1 (hC_disj hne)) hx hx'
  have hQ_rest_card : Q_rest.card = I_rest.card := Finset.card_image_of_injOn hC_inj
  have hGQ_disj : Disjoint G Q_rest := by
    rw [Finset.disjoint_left]
    intro s hsG hsQ
    rcases Finset.mem_image.1 hsQ with ⟨i, hi_rest, rfl⟩
    have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi_rest
    have hs_ne : (C i).Nonempty := (hG_mem (C i) hsG).1
    have hs_sub : C i ⊆ C i₀ := (hG_mem (C i) hsG).2.2
    rcases hs_ne with ⟨x, hx⟩
    exact (Set.disjoint_left.1 (hC_disj hne)) hx (hs_sub hx)
  refine ⟨G ∪ Q_rest, ?_, ?_, ?_, ?_⟩
  · rw [Finset.card_union_of_disjoint hGQ_disj, hG_card, hQ_rest_card, hI_rest_card]
    omega
  · intro s hs
    rw [Finset.mem_union] at hs
    rcases hs with hsG | hsQ
    · rcases hG_mem s hsG with ⟨hne, hconv, hsub⟩
      exact ⟨hne, hconv, i₀, hsub.trans Set.inter_subset_right⟩
    · rcases Finset.mem_image.1 hsQ with ⟨i, hi_rest, rfl⟩
      have hi_ne : i ∈ I_ne := Finset.mem_of_mem_erase hi_rest
      exact ⟨(Finset.mem_filter.1 hi_ne).2, hC_conv i, i, Set.inter_subset_right⟩
  · intro s hs t ht hst
    have hs' : s ∈ G ∨ s ∈ Q_rest := Finset.mem_union.1 (Finset.mem_coe.1 hs)
    have ht' : t ∈ G ∨ t ∈ Q_rest := Finset.mem_union.1 (Finset.mem_coe.1 ht)
    rcases hs' with hsG | hsQ <;> rcases ht' with htG | htQ
    · exact hG_disj hsG htG hst
    · rcases Finset.mem_image.1 htQ with ⟨i, hi_rest, rfl⟩
      have hne : i₀ ≠ i := (Finset.ne_of_mem_erase hi_rest).symm
      exact (hC_disj hne).mono_left (hG_mem s hsG).2.2
    · rcases Finset.mem_image.1 hsQ with ⟨i, hi_rest, rfl⟩
      have hne : i ≠ i₀ := Finset.ne_of_mem_erase hi_rest
      exact (hC_disj hne).mono_right (hG_mem t htG).2.2
    · rcases Finset.mem_image.1 hsQ with ⟨i, _, rfl⟩
      rcases Finset.mem_image.1 htQ with ⟨j, _, rfl⟩
      have hij : i ≠ j := by
        intro heq
        apply hst
        simp [heq]
      exact hC_disj hij
  · ext x
    simp only [Finset.coe_union, Set.sUnion_union, Set.mem_union, Set.mem_sUnion, Finset.mem_coe]
    constructor
    · rintro (⟨s, hsG, hxs⟩ | ⟨s, hsQ, hxs⟩)
      · exact ((hG_mem s hsG).2.2 hxs).1
      · rcases Finset.mem_image.1 hsQ with ⟨i, _, rfl⟩
        exact hxs.1
    · intro hx
      have hx_union : x ∈ ⋃ i, C i := by
        rw [hC_union]
        exact hx
      rcases Set.mem_iUnion.1 hx_union with ⟨i, hxi⟩
      by_cases hi : i = i₀
      · subst hi
        have hxs : x ∈ ⋃₀ (G : Set (Set (Fin 2 → ℝ))) := by
          rw [hG_union]
          exact hxi
        rcases Set.mem_sUnion.1 hxs with ⟨s, hsG, hxs'⟩
        exact Or.inl ⟨s, hsG, hxs'⟩
      · have hi_ne : i ∈ I_ne := Finset.mem_filter.2 ⟨Finset.mem_univ i, ⟨x, hxi⟩⟩
        have hi_rest : i ∈ I_rest := Finset.mem_erase.2 ⟨hi, hi_ne⟩
        exact Or.inr ⟨C i, Finset.mem_image_of_mem C hi_rest, hxi⟩
