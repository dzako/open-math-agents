import OMAReductions.R_arxiv_2502_05875_R1_H2_R2

/-!
A finite diagram failing the profinite assertion must have rank at
least three. If common upper bounds sharing a new simple root
always allow some common increase below them, interpolation follows,
and there must also be a cover adding both a simple root and another
root. To prove interpolation we maximize two lower bounds and minimize
two upper bounds. Their simple root memberships agree, even after
arbitrary sequences of reflections. This forces equality.

For small rank we obtain two chains and separate their elements by
quotients of size at most five. In arbitrary finite rank we consider a
finite semidistributive quotient and an involution at a simple wall.
The two original images, before and after the involution, together
with the simple membership bit, define a finer quotient. Its fibres
are intervals and it preserves all joins and meets. Each real root is
detected after finitely many refinements along a reflection word.

The independent researcher developed and formalized the small-rank
and Tits representation arguments. The theoretical researcher developed
and formalized the wall refinement and the obstruction principle.
-/

noncomputable section

namespace RankTwoBiclosed222

open OMA.S_arxiv_2502_05875

/-! ### Part 1: Basic Root Properties in `OMA.S_arxiv_2502_05875` -/

private lemma simpleRoot_eq_single {I : Type*} [DecidableEq I] (i : I) :
    simpleRoot i = Finsupp.single i (1 : ℝ) := by
  classical
  unfold simpleRoot
  congr

private lemma simpleRoot_mem_positiveRoots {I : Type*} (M : CoxeterMatrix I) (i : I) :
    simpleRoot i ∈ positiveRoots M := by
  classical
  refine ⟨fun j => ?_, i, [], rfl⟩
  rw [simpleRoot_eq_single, Finsupp.single_apply]
  split_ifs <;> norm_num

private lemma cartan_diag {I : Type*} (M : CoxeterMatrix I) (i : I) :
    cartan M i i = 2 := by
  unfold cartan
  rw [M.diagonal i]
  simp [Real.cos_pi]

private lemma reflect_involutive {I : Type*} (M : CoxeterMatrix I) (v : RootSpace I) (i : I) :
    reflect M (reflect M v i) i = v := by
  classical
  set s : ℝ := v.sum fun j z => z * cartan M j i
  have hsingle : s • simpleRoot i = Finsupp.single i s := by
    rw [simpleRoot_eq_single, Finsupp.smul_single', mul_one]
  have hsum : ((v - s • simpleRoot i).sum fun j z => z * cartan M j i) = -s := by
    have hadd : (v - s • simpleRoot i).sum (fun j z => z * cartan M j i) =
        v.sum (fun j z => z * cartan M j i) +
        (-(s • simpleRoot i)).sum (fun j z => z * cartan M j i) := by
      rw [sub_eq_add_neg]
      exact Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _)
    have hneg : (-(s • simpleRoot i)).sum (fun j z => z * cartan M j i) = -2 * s := by
      rw [hsingle, ← Finsupp.single_neg, Finsupp.sum_single_index (zero_mul _), cartan_diag]
      ring
    rw [hadd, hneg]
    change s + -2 * s = -s
    ring
  unfold reflect
  change (v - s • simpleRoot i) -
    ((v - s • simpleRoot i).sum fun j z => z * cartan M j i) • simpleRoot i = v
  rw [hsum]
  simp [neg_smul, sub_eq_add_neg, add_assoc]

private lemma reflect_zero {I : Type*} (M : CoxeterMatrix I) (i : I) :
    reflect M 0 i = 0 := by
  simp [reflect]

private lemma foldl_reflect_ne_zero {I : Type*} (M : CoxeterMatrix I) :
    ∀ (w : List I) (v : RootSpace I), v ≠ 0 → w.foldl (reflect M) v ≠ 0
  | [], v, hv => hv
  | i :: w, v, hv => by
      refine foldl_reflect_ne_zero M w _ ?_
      intro h0
      apply hv
      have := congrArg (fun u => reflect M u i) h0
      simpa [reflect_involutive, reflect_zero] using this

private lemma ne_zero_of_mem_positiveRoots {I : Type*} {M : CoxeterMatrix I}
    {v : RootSpace I} (hv : v ∈ positiveRoots M) : v ≠ 0 := by
  classical
  rcases hv.2 with ⟨i, w, rfl⟩
  refine foldl_reflect_ne_zero M w _ ?_
  intro h0
  have h1 := congrArg (fun u : RootSpace I => u i) h0
  rw [simpleRoot_eq_single, Finsupp.single_eq_same] at h1
  norm_num at h1

/-! ### Part 2: Explicit Finite Target Complete Lattices `M_2` (`Fin 4`) and `N_5` (`Fin 5`) -/

private def m2Le (a b : Fin 4) : Prop :=
  a = 0 ∨ b = 3 ∨ a = b

private def m2Join (a b : Fin 4) : Fin 4 :=
  if a = 0 then b else if b = 0 then a else if a = b then a else 3

private def m2Meet (a b : Fin 4) : Fin 4 :=
  if a = 3 then b else if b = 3 then a else if a = b then a else 0

private def m2Sup (S : Set (Fin 4)) : Fin 4 := by
  classical
  exact if (3 : Fin 4) ∈ S ∨ ((1 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S) then 3
    else if (1 : Fin 4) ∈ S then 1
    else if (2 : Fin 4) ∈ S then 2
    else 0

private def m2Inf (S : Set (Fin 4)) : Fin 4 := by
  classical
  exact if (0 : Fin 4) ∈ S ∨ ((1 : Fin 4) ∈ S ∧ (2 : Fin 4) ∈ S) then 0
    else if (1 : Fin 4) ∈ S then 1
    else if (2 : Fin 4) ∈ S then 2
    else 3

private theorem exists_m2CompleteLattice :
    ∃ F : CompleteLattice (Fin 4),
      (∀ S, @sSup (Fin 4) F.toSupSet S = m2Sup S) ∧
      (∀ S, @sInf (Fin 4) F.toInfSet S = m2Inf S) := by
  classical
  let F : CompleteLattice (Fin 4) :=
    { le := m2Le
      lt := fun a b => m2Le a b ∧ ¬ m2Le b a
      le_refl := fun _ => Or.inr (Or.inr rfl)
      le_trans := fun a b c hab hbc => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [m2Le]
      le_antisymm := fun a b hab hba => by
        fin_cases a <;> fin_cases b <;> simp_all [m2Le]
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      sup := m2Join
      le_sup_left := fun a b => by fin_cases a <;> fin_cases b <;> simp [m2Le, m2Join]
      le_sup_right := fun a b => by fin_cases a <;> fin_cases b <;> simp [m2Le, m2Join]
      sup_le := fun a b c hac hbc => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [m2Le, m2Join]
      inf := m2Meet
      inf_le_left := fun a b => by fin_cases a <;> fin_cases b <;> simp [m2Le, m2Meet]
      inf_le_right := fun a b => by fin_cases a <;> fin_cases b <;> simp [m2Le, m2Meet]
      le_inf := fun a b c hab hac => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [m2Le, m2Meet]
      top := 3
      le_top := fun _ => Or.inr (Or.inl rfl)
      bot := 0
      bot_le := fun _ => Or.inl rfl
      sSup := m2Sup
      isLUB_sSup := fun S => ⟨fun a ha => by
        change m2Le a (m2Sup S)
        unfold m2Sup
        split_ifs with h1 h2 h3
        · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exact Or.inl rfl
          · exact Or.inr (Or.inr rfl)
          · exfalso; exact h1 (Or.inr ⟨h2, ha⟩)
          · exfalso; exact h1 (Or.inl ha)
        · fin_cases a
          · exact Or.inl rfl
          · exfalso; exact h2 ha
          · exact Or.inr (Or.inr rfl)
          · exfalso; exact h1 (Or.inl ha)
        · fin_cases a
          · exact Or.inl rfl
          · exfalso; exact h2 ha
          · exfalso; exact h3 ha
          · exfalso; exact h1 (Or.inl ha),
        fun b hb => by
        change m2Le (m2Sup S) b
        unfold m2Sup
        split_ifs with h1 h2 h3
        · rcases h1 with h3m | ⟨h1m, h2m⟩
          · have h3b : m2Le 3 b := hb h3m
            fin_cases b <;> simp [m2Le] at h3b ⊢
          · have h1b : m2Le 1 b := hb h1m
            have h2b : m2Le 2 b := hb h2m
            fin_cases b <;> simp [m2Le] at h1b h2b ⊢
        · exact hb h2
        · exact hb h3
        · exact Or.inl rfl⟩
      sInf := m2Inf
      isGLB_sInf := fun S => ⟨fun a ha => by
        change m2Le (m2Inf S) a
        unfold m2Inf
        split_ifs with h1 h2 h3
        · exact Or.inl rfl
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exact Or.inr (Or.inr rfl)
          · exfalso; exact h1 (Or.inr ⟨h2, ha⟩)
          · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exfalso; exact h2 ha
          · exact Or.inr (Or.inr rfl)
          · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exfalso; exact h2 ha
          · exfalso; exact h3 ha
          · exact Or.inr (Or.inl rfl),
        fun b hb => by
        change m2Le b (m2Inf S)
        unfold m2Inf
        split_ifs with h1 h2 h3
        · rcases h1 with h0m | ⟨h1m, h2m⟩
          · have h0b : m2Le b 0 := hb h0m
            fin_cases b <;> simp [m2Le] at h0b ⊢
          · have h1b : m2Le b 1 := hb h1m
            have h2b : m2Le b 2 := hb h2m
            fin_cases b <;> simp [m2Le] at h1b h2b ⊢
        · exact hb h2
        · exact hb h3
        · exact Or.inr (Or.inl rfl)⟩ }
  exact ⟨F, fun _ => rfl, fun _ => rfl⟩

private def n5Le (a b : Fin 5) : Prop :=
  a = 0 ∨ b = 4 ∨ a = b ∨ (a = 1 ∧ b = 2)

private def n5Join (a b : Fin 5) : Fin 5 :=
  if a = 0 then b
  else if b = 0 then a
  else if a = b then a
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 2
  else 4

private def n5Meet (a b : Fin 5) : Fin 5 :=
  if a = 4 then b
  else if b = 4 then a
  else if a = b then a
  else if (a = 1 ∧ b = 2) ∨ (a = 2 ∧ b = 1) then 1
  else 0

private def n5Sup (S : Set (Fin 5)) : Fin 5 := by
  classical
  exact if (4 : Fin 5) ∈ S ∨ (((1 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S) ∧ (3 : Fin 5) ∈ S) then 4
    else if (3 : Fin 5) ∈ S then 3
    else if (2 : Fin 5) ∈ S then 2
    else if (1 : Fin 5) ∈ S then 1
    else 0

private def n5Inf (S : Set (Fin 5)) : Fin 5 := by
  classical
  exact if (0 : Fin 5) ∈ S ∨ (((1 : Fin 5) ∈ S ∨ (2 : Fin 5) ∈ S) ∧ (3 : Fin 5) ∈ S) then 0
    else if (3 : Fin 5) ∈ S then 3
    else if (1 : Fin 5) ∈ S then 1
    else if (2 : Fin 5) ∈ S then 2
    else 4

private theorem exists_n5CompleteLattice :
    ∃ F : CompleteLattice (Fin 5),
      (∀ S, @sSup (Fin 5) F.toSupSet S = n5Sup S) ∧
      (∀ S, @sInf (Fin 5) F.toInfSet S = n5Inf S) := by
  classical
  let F : CompleteLattice (Fin 5) :=
    { le := n5Le
      lt := fun a b => n5Le a b ∧ ¬ n5Le b a
      le_refl := fun _ => Or.inr (Or.inr (Or.inl rfl))
      le_trans := fun a b c hab hbc => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [n5Le]
      le_antisymm := fun a b hab hba => by
        fin_cases a <;> fin_cases b <;> simp_all [n5Le]
      lt_iff_le_not_ge := fun _ _ => Iff.rfl
      sup := n5Join
      le_sup_left := fun a b => by fin_cases a <;> fin_cases b <;> simp [n5Le, n5Join]
      le_sup_right := fun a b => by fin_cases a <;> fin_cases b <;> simp [n5Le, n5Join]
      sup_le := fun a b c hac hbc => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [n5Le, n5Join]
      inf := n5Meet
      inf_le_left := fun a b => by fin_cases a <;> fin_cases b <;> simp [n5Le, n5Meet]
      inf_le_right := fun a b => by fin_cases a <;> fin_cases b <;> simp [n5Le, n5Meet]
      le_inf := fun a b c hab hac => by
        fin_cases a <;> fin_cases b <;> fin_cases c <;> simp_all [n5Le, n5Meet]
      top := 4
      le_top := fun _ => Or.inr (Or.inl rfl)
      bot := 0
      bot_le := fun _ => Or.inl rfl
      sSup := n5Sup
      isLUB_sSup := fun S => ⟨fun a ha => by
        change n5Le a (n5Sup S)
        unfold n5Sup
        split_ifs with h1 h2 h3 h4
        · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exact Or.inl rfl
          · exfalso; exact h1 (Or.inr ⟨Or.inl ha, h2⟩)
          · exfalso; exact h1 (Or.inr ⟨Or.inr ha, h2⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exfalso; exact h1 (Or.inl ha)
        · fin_cases a
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exfalso; exact h2 ha
          · exfalso; exact h1 (Or.inl ha)
        · fin_cases a
          · exact Or.inl rfl
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exfalso; exact h3 ha
          · exfalso; exact h2 ha
          · exfalso; exact h1 (Or.inl ha)
        · fin_cases a
          · exact Or.inl rfl
          · exfalso; exact h4 ha
          · exfalso; exact h3 ha
          · exfalso; exact h2 ha
          · exfalso; exact h1 (Or.inl ha),
        fun b hb => by
        change n5Le (n5Sup S) b
        unfold n5Sup
        split_ifs with h1 h2 h3 h4
        · rcases h1 with h4m | ⟨h12, h3m⟩
          · have h4b : n5Le 4 b := hb h4m
            fin_cases b <;> simp [n5Le] at h4b ⊢
          · rcases h12 with h1m | h2m
            · have h1b : n5Le 1 b := hb h1m
              have h3b : n5Le 3 b := hb h3m
              fin_cases b <;> simp [n5Le] at h1b h3b ⊢
            · have h2b : n5Le 2 b := hb h2m
              have h3b : n5Le 3 b := hb h3m
              fin_cases b <;> simp [n5Le] at h2b h3b ⊢
        · exact hb h2
        · exact hb h3
        · exact hb h4
        · exact Or.inl rfl⟩
      sInf := n5Inf
      isGLB_sInf := fun S => ⟨fun a ha => by
        change n5Le (n5Inf S) a
        unfold n5Inf
        split_ifs with h1 h2 h3 h4
        · exact Or.inl rfl
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exfalso; exact h1 (Or.inr ⟨Or.inl ha, h2⟩)
          · exfalso; exact h1 (Or.inr ⟨Or.inr ha, h2⟩)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
          · exfalso; exact h2 ha
          · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exfalso; exact h3 ha
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exfalso; exact h2 ha
          · exact Or.inr (Or.inl rfl)
        · fin_cases a
          · exfalso; exact h1 (Or.inl ha)
          · exfalso; exact h3 ha
          · exfalso; exact h4 ha
          · exfalso; exact h2 ha
          · exact Or.inr (Or.inl rfl),
        fun b hb => by
        change n5Le b (n5Inf S)
        unfold n5Inf
        split_ifs with h1 h2 h3 h4
        · rcases h1 with h0m | ⟨h12, h3m⟩
          · have h0b : n5Le b 0 := hb h0m
            fin_cases b <;> simp [n5Le] at h0b ⊢
          · rcases h12 with h1m | h2m
            · have h1b : n5Le b 1 := hb h1m
              have h3b : n5Le b 3 := hb h3m
              fin_cases b <;> simp [n5Le] at h1b h3b ⊢
            · have h2b : n5Le b 2 := hb h2m
              have h3b : n5Le b 3 := hb h3m
              fin_cases b <;> simp [n5Le] at h2b h3b ⊢
        · exact hb h2
        · exact hb h3
        · exact hb h4
        · exact Or.inr (Or.inl rfl)⟩ }
  exact ⟨F, fun _ => rfl, fun _ => rfl⟩

/-! ### Part 3: Basic Biclosed Elements & Uniform Rank-2 Proof -/

private def botBiclosed {I : Type*} (M : CoxeterMatrix I) : Biclosed M :=
  ⟨∅, Set.empty_subset _, by
    intro u _ hu; exact False.elim hu,
    by
      intro u v _ _ a b _ _ hr
      exact ⟨hr, fun h => h⟩⟩

private def topBiclosed {I : Type*} (M : CoxeterMatrix I) : Biclosed M :=
  ⟨positiveRoots M, Set.Subset.rfl, by
    intro _ _ _ _ _ _ _ _ hr; exact hr,
    by
      intro u _ hu; exact False.elim (hu.2 hu.1)⟩

private def axisBiclosed {I : Type*} (M : CoxeterMatrix I) (j₀ j₁ : I) (_hjne : j₀ ≠ j₁) : Biclosed M :=
  ⟨{v ∈ positiveRoots M | v j₁ = 0}, fun _ hv => hv.1, by
    intro u v hu hv a b _ _ hr
    refine ⟨hr, ?_⟩
    simp only [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul, hu.2, hv.2, mul_zero, add_zero],
    by
      intro u v hu hv a b ha hb hr
      refine ⟨hr, ?_⟩
      intro h0
      have hu1 : 0 < u j₁ := lt_of_le_of_ne (hu.1.1 j₁) (Ne.symm fun h => hu.2 ⟨hu.1, h⟩)
      have hv1 : 0 < v j₁ := lt_of_le_of_ne (hv.1.1 j₁) (Ne.symm fun h => hv.2 ⟨hv.1, h⟩)
      have hsum0 : a * u j₁ + b * v j₁ = 0 := by
        simpa [Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] using h0.2
      have ha0 : a = 0 := by nlinarith
      have hb0 : b = 0 := by nlinarith
      exact ne_zero_of_mem_positiveRoots hr (by simp [ha0, hb0])⟩

private lemma axisBiclosed_mem_self {I : Type*} (M : CoxeterMatrix I) (j₀ j₁ : I) (hjne : j₀ ≠ j₁) :
    simpleRoot j₀ ∈ (axisBiclosed M j₀ j₁ hjne).val := by
  classical
  refine ⟨simpleRoot_mem_positiveRoots M j₀, ?_⟩
  rw [simpleRoot_eq_single, Finsupp.single_apply, if_neg hjne]

private lemma axisBiclosed_notMem_other {I : Type*} (M : CoxeterMatrix I) (j₀ j₁ : I) (hjne : j₀ ≠ j₁) :
    simpleRoot j₁ ∉ (axisBiclosed M j₀ j₁ hjne).val := by
  classical
  intro h
  have h1 := h.2
  rw [simpleRoot_eq_single, Finsupp.single_eq_same] at h1
  norm_num at h1

section RankTwoCore

private lemma vec_decomp {I : Type} {i₀ i₁ : I} (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁)
    (v : RootSpace I) :
    v = v i₀ • simpleRoot i₀ + v i₁ • simpleRoot i₁ := by
  classical
  ext i
  rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
    simpleRoot_eq_single, simpleRoot_eq_single, Finsupp.single_apply, Finsupp.single_apply]
  rcases hcov i with rfl | rfl
  · simp [hne.symm]
  · simp [hne]

private lemma mem_all_of_both_axes {I : Type} (M : CoxeterMatrix I) {i₀ i₁ : I}
    (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) (B : Biclosed M)
    (h0 : simpleRoot i₀ ∈ B.val) (h1 : simpleRoot i₁ ∈ B.val) :
    B.val = positiveRoots M := by
  apply Set.Subset.antisymm B.property.1
  intro v hv
  have hdec := vec_decomp hne hcov v
  rw [hdec]
  exact B.property.2.1 _ _ h0 h1 (v i₀) (v i₁) (hv.1 i₀) (hv.1 i₁) (hdec ▸ hv)

private lemma eq_empty_of_neither_axis {I : Type} (M : CoxeterMatrix I) {i₀ i₁ : I}
    (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) (B : Biclosed M)
    (h0 : simpleRoot i₀ ∉ B.val) (h1 : simpleRoot i₁ ∉ B.val) :
    B.val = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro v hv
  have hvR : v ∈ positiveRoots M := B.property.1 hv
  have hdec := vec_decomp hne hcov v
  have hnot := B.property.2.2 _ _
    ⟨simpleRoot_mem_positiveRoots M i₀, h0⟩
    ⟨simpleRoot_mem_positiveRoots M i₁, h1⟩
    (v i₀) (v i₁) (hvR.1 i₀) (hvR.1 i₁) (hdec ▸ hvR)
  exact hnot.2 (hdec ▸ hv)

private lemma chain_total {I : Type} (M : CoxeterMatrix I) {i₀ i₁ : I}
    (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) (A B : Biclosed M)
    (hA0 : simpleRoot i₀ ∈ A.val) (hB0 : simpleRoot i₀ ∈ B.val) :
    A.val ⊆ B.val ∨ B.val ⊆ A.val := by
  classical
  by_contra h
  push Not at h
  rcases h with ⟨hAB, hBA⟩
  obtain ⟨x, hxA, hxB⟩ := Set.not_subset.mp hAB
  obtain ⟨y, hyB, hyA⟩ := Set.not_subset.mp hBA
  have hxR : x ∈ positiveRoots M := A.property.1 hxA
  have hyR : y ∈ positiveRoots M := B.property.1 hyB
  have hx1 : 0 < x i₁ := by
    refine lt_of_le_of_ne (hxR.1 i₁) (Ne.symm fun h0 => hxB ?_)
    have hdec : x i₀ • simpleRoot i₀ + (0 : ℝ) • simpleRoot i₀ = x := by
      have := vec_decomp hne hcov x
      rw [h0, zero_smul, add_zero] at this
      simpa using this.symm
    rw [← hdec]
    exact B.property.2.1 _ _ hB0 hB0 (x i₀) 0 (hxR.1 i₀) le_rfl (hdec.symm ▸ hxR)
  have hy1 : 0 < y i₁ := by
    refine lt_of_le_of_ne (hyR.1 i₁) (Ne.symm fun h0 => hyA ?_)
    have hdec : y i₀ • simpleRoot i₀ + (0 : ℝ) • simpleRoot i₀ = y := by
      have := vec_decomp hne hcov y
      rw [h0, zero_smul, add_zero] at this
      simpa using this.symm
    rw [← hdec]
    exact A.property.2.1 _ _ hA0 hA0 (y i₀) 0 (hyR.1 i₀) le_rfl (hdec.symm ▸ hyR)
  by_cases hdet : x i₁ * y i₀ ≤ x i₀ * y i₁
  · set α : ℝ := (x i₀ * y i₁ - x i₁ * y i₀) / y i₁
    set β : ℝ := x i₁ / y i₁
    have hα : 0 ≤ α := div_nonneg (by linarith) hy1.le
    have hβ : 0 ≤ β := div_nonneg hx1.le hy1.le
    have heq : α • simpleRoot i₀ + β • y = x := by
      ext i
      rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
        simpleRoot_eq_single, Finsupp.single_apply]
      rcases hcov i with rfl | rfl
      · simp only [↓reduceIte, mul_one, α, β]
        field_simp [hy1.ne']
        ring
      · simp only [hne, ↓reduceIte, mul_zero, zero_add, β]
        field_simp [hy1.ne']
    exact hxB (heq ▸ B.property.2.1 _ _ hB0 hyB α β hα hβ (heq.symm ▸ hxR))
  · push Not at hdet
    set α : ℝ := (y i₀ * x i₁ - y i₁ * x i₀) / x i₁
    set β : ℝ := y i₁ / x i₁
    have hα : 0 ≤ α := div_nonneg (by linarith) hx1.le
    have hβ : 0 ≤ β := div_nonneg hy1.le hx1.le
    have heq : α • simpleRoot i₀ + β • x = y := by
      ext i
      rw [Finsupp.add_apply, Finsupp.smul_apply, Finsupp.smul_apply, smul_eq_mul, smul_eq_mul,
        simpleRoot_eq_single, Finsupp.single_apply]
      rcases hcov i with rfl | rfl
      · simp only [↓reduceIte, mul_one, α, β]
        field_simp [hx1.ne']
        ring
      · simp only [hne, ↓reduceIte, mul_zero, zero_add, β]
        field_simp [hx1.ne']
    exact hyA (heq ▸ A.property.2.1 _ _ hA0 hxA α β hα hβ (heq.symm ▸ hyR))

private def chainUnion {I : Type} (M : CoxeterMatrix I) {i₀ i₁ : I}
    (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) (S : Set (Biclosed M))
    (h0 : ∀ B ∈ S, simpleRoot i₀ ∈ B.val) : Biclosed M :=
  ⟨⋃ B ∈ S, B.val, by
    intro v hv
    rcases Set.mem_iUnion₂.mp hv with ⟨B, _, hvB⟩
    exact B.property.1 hvB,
    by
      intro u v hu hv a b ha hb hr
      rcases Set.mem_iUnion₂.mp hu with ⟨A, hAS, huA⟩
      rcases Set.mem_iUnion₂.mp hv with ⟨B, hBS, hvB⟩
      rcases chain_total M hne hcov A B (h0 A hAS) (h0 B hBS) with hAB | hBA
      · exact Set.mem_iUnion₂.mpr ⟨B, hBS, B.property.2.1 u v (hAB huA) hvB a b ha hb hr⟩
      · exact Set.mem_iUnion₂.mpr ⟨A, hAS, A.property.2.1 u v huA (hBA hvB) a b ha hb hr⟩,
    by
      intro u v hu hv a b ha hb hr
      refine ⟨hr, fun hmem => ?_⟩
      rcases Set.mem_iUnion₂.mp hmem with ⟨B, hBS, hB⟩
      have huB : u ∈ positiveRoots M \ B.val :=
        ⟨hu.1, fun h => hu.2 (Set.mem_iUnion₂.mpr ⟨B, hBS, h⟩)⟩
      have hvB : v ∈ positiveRoots M \ B.val :=
        ⟨hv.1, fun h => hv.2 (Set.mem_iUnion₂.mpr ⟨B, hBS, h⟩)⟩
      exact (B.property.2.2 u v huB hvB a b ha hb hr).2 hB⟩

private def chainInter {I : Type} (M : CoxeterMatrix I) {i₀ i₁ : I}
    (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) (S : Set (Biclosed M))
    (hneS : S.Nonempty) (h0 : ∀ B ∈ S, simpleRoot i₀ ∈ B.val) : Biclosed M :=
  ⟨⋂ B ∈ S, B.val, by
    intro v hv
    obtain ⟨B, hBS⟩ := hneS
    exact B.property.1 (Set.mem_iInter₂.mp hv B hBS),
    by
      intro u v hu hv a b ha hb hr
      exact Set.mem_iInter₂.mpr fun B hBS =>
        B.property.2.1 u v (Set.mem_iInter₂.mp hu B hBS) (Set.mem_iInter₂.mp hv B hBS) a b ha hb hr,
    by
      classical
      intro u v hu hv a b ha hb hr
      refine ⟨hr, fun hmem => ?_⟩
      have hu' : ∃ A ∈ S, u ∉ A.val := by
        by_contra hall; push Not at hall
        exact hu.2 (Set.mem_iInter₂.mpr hall)
      have hv' : ∃ B ∈ S, v ∉ B.val := by
        by_contra hall; push Not at hall
        exact hv.2 (Set.mem_iInter₂.mpr hall)
      obtain ⟨A, hAS, huA⟩ := hu'
      obtain ⟨B, hBS, hvB⟩ := hv'
      rcases chain_total M hne hcov A B (h0 A hAS) (h0 B hBS) with hAB | hBA
      · have hvA : v ∉ A.val := fun h => hvB (hAB h)
        exact (A.property.2.2 u v ⟨hu.1, huA⟩ ⟨hv.1, hvA⟩ a b ha hb hr).2
          (Set.mem_iInter₂.mp hmem A hAS)
      · have huB : u ∉ B.val := fun h => huA (hBA h)
        exact (B.property.2.2 u v ⟨hu.1, huB⟩ ⟨hv.1, hvB⟩ a b ha hb hr).2
          (Set.mem_iInter₂.mp hmem B hBS)⟩

private lemma chainUnion_val {I : Type} (M : CoxeterMatrix I) {i₀ i₁ : I}
    (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) (S : Set (Biclosed M))
    (h0 : ∀ B ∈ S, simpleRoot i₀ ∈ B.val) :
    (chainUnion M hne hcov S h0).val = ⋃ B ∈ S, B.val := rfl

private lemma chainInter_val {I : Type} (M : CoxeterMatrix I) {i₀ i₁ : I}
    (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) (S : Set (Biclosed M))
    (hneS : S.Nonempty) (h0 : ∀ B ∈ S, simpleRoot i₀ ∈ B.val) :
    (chainInter M hne hcov S hneS h0).val = ⋂ B ∈ S, B.val := rfl

private def biclosedSup {I : Type} (M : CoxeterMatrix I) {i₀ i₁ : I}
    (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) (S : Set (Biclosed M)) : Biclosed M := by
  classical
  exact
    if (∃ B ∈ S, simpleRoot i₀ ∈ B.val) ∧ (∃ B ∈ S, simpleRoot i₁ ∈ B.val) then
      topBiclosed M
    else if ∃ B ∈ S, simpleRoot i₀ ∈ B.val then
      chainUnion M hne hcov {B ∈ S | simpleRoot i₀ ∈ B.val} (fun _ h => h.2)
    else if ∃ B ∈ S, simpleRoot i₁ ∈ B.val then
      chainUnion M hne.symm (fun i => (hcov i).symm) {B ∈ S | simpleRoot i₁ ∈ B.val} (fun _ h => h.2)
    else
      botBiclosed M

private def biclosedInf {I : Type} (M : CoxeterMatrix I) {i₀ i₁ : I}
    (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) (S : Set (Biclosed M)) : Biclosed M := by
  classical
  exact
    if hbot : (∃ B ∈ S, simpleRoot i₀ ∉ B.val) ∧ (∃ B ∈ S, simpleRoot i₁ ∉ B.val) then
      botBiclosed M
    else if h1 : ∃ B ∈ S, simpleRoot i₁ ∉ B.val then
      chainInter M hne hcov {B ∈ S | simpleRoot i₁ ∉ B.val}
        (let ⟨B, hBS, hB1⟩ := h1; ⟨B, hBS, hB1⟩)
        (fun B h => by by_contra h0; exact hbot ⟨⟨B, h.1, h0⟩, ⟨B, h.1, h.2⟩⟩)
    else if h0 : ∃ B ∈ S, simpleRoot i₀ ∉ B.val then
      chainInter M hne.symm (fun i => (hcov i).symm) {B ∈ S | simpleRoot i₀ ∉ B.val}
        (let ⟨B, hBS, hB0⟩ := h0; ⟨B, hBS, hB0⟩)
        (fun B h => by by_contra h1'; exact hbot ⟨⟨B, h.1, h.2⟩, ⟨B, h.1, h1'⟩⟩)
    else
      topBiclosed M

private lemma isLUB_biclosedSup {I : Type} (M : CoxeterMatrix I) {i₀ i₁ : I}
    (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) (S : Set (Biclosed M)) :
    IsLUB S (biclosedSup M hne hcov S) := by
  classical
  constructor
  · intro B hBS
    change B.val ⊆ (biclosedSup M hne hcov S).val
    unfold biclosedSup
    split_ifs with htop h0 h1
    · exact B.property.1
    · by_cases hB0 : simpleRoot i₀ ∈ B.val
      · intro v hv; exact Set.mem_iUnion₂.mpr ⟨B, ⟨hBS, hB0⟩, hv⟩
      · have hB1 : simpleRoot i₁ ∉ B.val := fun h => htop ⟨h0, ⟨B, hBS, h⟩⟩
        rw [eq_empty_of_neither_axis M hne hcov B hB0 hB1]; exact Set.empty_subset _
    · by_cases hB1 : simpleRoot i₁ ∈ B.val
      · intro v hv; exact Set.mem_iUnion₂.mpr ⟨B, ⟨hBS, hB1⟩, hv⟩
      · have hB0 : simpleRoot i₀ ∉ B.val := fun h => h0 ⟨B, hBS, h⟩
        rw [eq_empty_of_neither_axis M hne hcov B hB0 hB1]; exact Set.empty_subset _
    · have hB0 : simpleRoot i₀ ∉ B.val := fun h => h0 ⟨B, hBS, h⟩
      have hB1 : simpleRoot i₁ ∉ B.val := fun h => h1 ⟨B, hBS, h⟩
      rw [eq_empty_of_neither_axis M hne hcov B hB0 hB1]; exact Set.Subset.rfl
  · intro U hU
    change (biclosedSup M hne hcov S).val ⊆ U.val
    unfold biclosedSup
    split_ifs with htop h0 h1
    · rcases htop with ⟨⟨A, hAS, hA0⟩, ⟨B, hBS, hB1⟩⟩
      have hU0 : simpleRoot i₀ ∈ U.val := (show A.val ⊆ U.val from hU hAS) hA0
      have hU1 : simpleRoot i₁ ∈ U.val := (show B.val ⊆ U.val from hU hBS) hB1
      rw [mem_all_of_both_axes M hne hcov U hU0 hU1]; exact Set.Subset.rfl
    · intro v hv
      rcases Set.mem_iUnion₂.mp hv with ⟨B, ⟨hBS, _⟩, hvB⟩
      exact (show B.val ⊆ U.val from hU hBS) hvB
    · intro v hv
      rcases Set.mem_iUnion₂.mp hv with ⟨B, ⟨hBS, _⟩, hvB⟩
      exact (show B.val ⊆ U.val from hU hBS) hvB
    · exact Set.empty_subset _

private lemma isGLB_biclosedInf {I : Type} (M : CoxeterMatrix I) {i₀ i₁ : I}
    (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) (S : Set (Biclosed M)) :
    IsGLB S (biclosedInf M hne hcov S) := by
  classical
  constructor
  · intro B hBS
    change (biclosedInf M hne hcov S).val ⊆ B.val
    unfold biclosedInf
    split_ifs with hbot h1 h0
    · exact Set.empty_subset _
    · by_cases hB1 : simpleRoot i₁ ∉ B.val
      · intro v hv; exact Set.mem_iInter₂.mp hv B ⟨hBS, hB1⟩
      · push Not at hB1
        have hB0 : simpleRoot i₀ ∈ B.val := by
          by_contra h0'; exact hbot ⟨⟨B, hBS, h0'⟩, h1⟩
        rw [mem_all_of_both_axes M hne hcov B hB0 hB1]
        exact (chainInter M hne hcov _ _ _).property.1
    · by_cases hB0 : simpleRoot i₀ ∉ B.val
      · intro v hv; exact Set.mem_iInter₂.mp hv B ⟨hBS, hB0⟩
      · push Not at hB0
        have hB1 : simpleRoot i₁ ∈ B.val := by
          by_contra h1'; exact h1 ⟨B, hBS, h1'⟩
        rw [mem_all_of_both_axes M hne hcov B hB0 hB1]
        exact (chainInter M hne.symm _ _ _ _).property.1
    · have hB0 : simpleRoot i₀ ∈ B.val := by by_contra h; exact h0 ⟨B, hBS, h⟩
      have hB1 : simpleRoot i₁ ∈ B.val := by by_contra h; exact h1 ⟨B, hBS, h⟩
      rw [mem_all_of_both_axes M hne hcov B hB0 hB1]; exact Set.Subset.rfl
  · intro U hU
    change U.val ⊆ (biclosedInf M hne hcov S).val
    unfold biclosedInf
    split_ifs with hbot h1 h0
    · rcases hbot with ⟨⟨A, hAS, hA0⟩, ⟨B, hBS, hB1⟩⟩
      have hU0 : simpleRoot i₀ ∉ U.val := fun h => hA0 ((show U.val ⊆ A.val from hU hAS) h)
      have hU1 : simpleRoot i₁ ∉ U.val := fun h => hB1 ((show U.val ⊆ B.val from hU hBS) h)
      rw [eq_empty_of_neither_axis M hne hcov U hU0 hU1]; exact Set.Subset.rfl
    · intro v hv; exact Set.mem_iInter₂.mpr fun B hB => (show U.val ⊆ B.val from hU hB.1) hv
    · intro v hv; exact Set.mem_iInter₂.mpr fun B hB => (show U.val ⊆ B.val from hU hB.1) hv
    · exact U.property.1

private theorem rankTwo_main {I : Type} (M : CoxeterMatrix I) {i₀ i₁ : I}
    (hne : i₀ ≠ i₁) (hcov : ∀ i : I, i = i₀ ∨ i = i₁) :
    ∃ L : CompleteLattice (Biclosed M),
      (∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  classical
  let : SupSet (Biclosed M) := ⟨biclosedSup M hne hcov⟩
  let L : CompleteLattice (Biclosed M) :=
    completeLatticeOfSup (Biclosed M) (isLUB_biclosedSup M hne hcov)
  have hsSup_eq : ∀ S : Set (Biclosed M), sSup S = biclosedSup M hne hcov S :=
    fun S => (isLUB_biclosedSup M hne hcov S).sSup_eq
  have hsInf_eq : ∀ S : Set (Biclosed M), sInf S = biclosedInf M hne hcov S :=
    fun S => (isGLB_biclosedInf M hne hcov S).sInf_eq
  have hsd : IsSemidistributive (Biclosed M) := by
    have hsub_or (a b : Biclosed M) (ha0 : simpleRoot i₀ ∈ a.val) (hb0 : simpleRoot i₀ ∈ b.val) :
        a ≤ b ∨ b ≤ a := chain_total M hne hcov a b ha0 hb0
    have hsub_or1 (a b : Biclosed M) (ha1 : simpleRoot i₁ ∈ a.val) (hb1 : simpleRoot i₁ ∈ b.val) :
        a ≤ b ∨ b ≤ a := chain_total M hne.symm (fun i => (hcov i).symm) a b ha1 hb1
    have hbot_eq (a : Biclosed M) (h0 : simpleRoot i₀ ∉ a.val) (h1 : simpleRoot i₁ ∉ a.val) :
        a = ⊥ := by
      apply le_antisymm _ bot_le
      change a.val ⊆ (⊥ : Biclosed M).val
      rw [eq_empty_of_neither_axis M hne hcov a h0 h1]
      exact Set.empty_subset _
    have htop_eq (a : Biclosed M) (h0 : simpleRoot i₀ ∈ a.val) (h1 : simpleRoot i₁ ∈ a.val) :
        a = ⊤ := by
      apply le_antisymm le_top
      change (⊤ : Biclosed M).val ⊆ a.val
      rw [mem_all_of_both_axes M hne hcov a h0 h1]
      exact (⊤ : Biclosed M).property.1
    have htop_mem (j : I) : simpleRoot j ∈ (⊤ : Biclosed M).val := by
      have hle : topBiclosed M ≤ ⊤ := le_top
      exact hle (simpleRoot_mem_positiveRoots M j)
    have hbot_notMem (j : I) : simpleRoot j ∉ (⊥ : Biclosed M).val := by
      have hle : ⊥ ≤ botBiclosed M := bot_le
      exact fun h => hle h
    have hsup_top (a b : Biclosed M) (ha0 : simpleRoot i₀ ∈ a.val) (hb1 : simpleRoot i₁ ∈ b.val) :
        a ⊔ b = ⊤ := by
      apply htop_eq
      · exact (show a ≤ a ⊔ b from le_sup_left) ha0
      · exact (show b ≤ a ⊔ b from le_sup_right) hb1
    have hinf_bot (a b : Biclosed M) (ha0 : simpleRoot i₀ ∉ a.val) (hb1 : simpleRoot i₁ ∉ b.val) :
        a ⊓ b = ⊥ := by
      apply hbot_eq
      · exact fun h => ha0 ((show a ⊓ b ≤ a from inf_le_left) h)
      · exact fun h => hb1 ((show a ⊓ b ≤ b from inf_le_right) h)
    have hopp : ∀ y z : Biclosed M, ¬ (y ≤ z ∨ z ≤ y) →
        y ≠ ⊥ ∧ z ≠ ⊥ ∧ y ≠ ⊤ ∧ z ≠ ⊤ ∧
        ((simpleRoot i₀ ∈ y.val ∧ simpleRoot i₁ ∉ y.val ∧
          simpleRoot i₁ ∈ z.val ∧ simpleRoot i₀ ∉ z.val) ∨
         (simpleRoot i₁ ∈ y.val ∧ simpleRoot i₀ ∉ y.val ∧
          simpleRoot i₀ ∈ z.val ∧ simpleRoot i₁ ∉ z.val)) := by
      intro y z hyz
      push Not at hyz
      have hyb : y ≠ ⊥ := fun h => hyz.1 (h ▸ bot_le)
      have hzb : z ≠ ⊥ := fun h => hyz.2 (h ▸ bot_le)
      have hyt : y ≠ ⊤ := fun h => hyz.2 (h ▸ le_top)
      have hzt : z ≠ ⊤ := fun h => hyz.1 (h ▸ le_top)
      refine ⟨hyb, hzb, hyt, hzt, ?_⟩
      have hy_ax : simpleRoot i₀ ∈ y.val ∨ simpleRoot i₁ ∈ y.val := by
        by_contra h; push Not at h; exact hyb (hbot_eq y h.1 h.2)
      have hz_ax : simpleRoot i₀ ∈ z.val ∨ simpleRoot i₁ ∈ z.val := by
        by_contra h; push Not at h; exact hzb (hbot_eq z h.1 h.2)
      rcases hy_ax with hy0 | hy1 <;> rcases hz_ax with hz0 | hz1
      · exfalso; exact (hsub_or y z hy0 hz0).elim hyz.1 hyz.2
      · exact Or.inl ⟨hy0, fun hy1 => hyt (htop_eq y hy0 hy1), hz1, fun hz0 => hzt (htop_eq z hz0 hz1)⟩
      · exact Or.inr ⟨hy1, fun hy0 => hyt (htop_eq y hy0 hy1), hz0, fun hz1 => hzt (htop_eq z hz0 hz1)⟩
      · exfalso; exact (hsub_or1 y z hy1 hz1).elim hyz.1 hyz.2
    constructor
    · intro x y z hxyz
      by_cases hyz : y ≤ z ∨ z ≤ y
      · rcases hyz with h1 | h2
        · rw [inf_eq_left.mpr h1]
        · rw [inf_eq_right.mpr h2, hxyz]
      · obtain ⟨_, _, hyt, hzt, hy_opp_z⟩ := hopp y z hyz
        by_cases hx0 : simpleRoot i₀ ∈ x.val <;> by_cases hx1 : simpleRoot i₁ ∈ x.val
        · have hxtop : x = ⊤ := htop_eq x hx0 hx1; simp [hxtop]
        · rcases hy_opp_z with ⟨hy0, _, hz1, _⟩ | ⟨hy1, _, hz0, _⟩
          · rw [hsup_top x z hx0 hz1] at hxyz
            rcases hsub_or x y hx0 hy0 with hxy | hyx
            · rw [sup_eq_right.mpr hxy] at hxyz; exact False.elim (hyt hxyz)
            · rw [sup_eq_left.mpr hyx] at hxyz; exact False.elim (hx1 (hxyz ▸ htop_mem i₁))
          · rw [hsup_top x y hx0 hy1] at hxyz
            rcases hsub_or x z hx0 hz0 with hxz | hzx
            · rw [sup_eq_right.mpr hxz] at hxyz; exact False.elim (hzt hxyz.symm)
            · rw [sup_eq_left.mpr hzx] at hxyz; exact False.elim (hx1 (hxyz.symm ▸ htop_mem i₁))
        · rcases hy_opp_z with ⟨hy0, _, hz1, _⟩ | ⟨hy1, _, hz0, _⟩
          · rw [sup_comm x y, hsup_top y x hy0 hx1] at hxyz
            rcases hsub_or1 x z hx1 hz1 with hxz | hzx
            · rw [sup_eq_right.mpr hxz] at hxyz; exact False.elim (hzt hxyz.symm)
            · rw [sup_eq_left.mpr hzx] at hxyz; exact False.elim (hx0 (hxyz.symm ▸ htop_mem i₀))
          · rw [sup_comm x z, hsup_top z x hz0 hx1] at hxyz
            rcases hsub_or1 x y hx1 hy1 with hxy | hyx
            · rw [sup_eq_right.mpr hxy] at hxyz; exact False.elim (hyt hxyz)
            · rw [sup_eq_left.mpr hyx] at hxyz; exact False.elim (hx0 (hxyz ▸ htop_mem i₀))
        · have hxbot : x = ⊥ := hbot_eq x hx0 hx1
          rw [hxbot, bot_sup_eq, bot_sup_eq] at hxyz
          exfalso; exact hyz (Or.inl hxyz.le)
    · intro x y z hxyz
      by_cases hyz : y ≤ z ∨ z ≤ y
      · rcases hyz with h1 | h2
        · rw [sup_eq_right.mpr h1, hxyz]
        · rw [sup_eq_left.mpr h2]
      · obtain ⟨hyb, hzb, _, _, hy_opp_z⟩ := hopp y z hyz
        by_cases hx0 : simpleRoot i₀ ∈ x.val <;> by_cases hx1 : simpleRoot i₁ ∈ x.val
        · have hxtop : x = ⊤ := htop_eq x hx0 hx1
          rw [hxtop, top_inf_eq, top_inf_eq] at hxyz
          exfalso; exact hyz (Or.inl hxyz.le)
        · rcases hy_opp_z with ⟨hy0, _, _, hz0⟩ | ⟨_, hy0, hz0, _⟩
          · rw [inf_comm x z, hinf_bot z x hz0 hx1] at hxyz
            rcases hsub_or x y hx0 hy0 with hxy | hyx
            · rw [inf_eq_left.mpr hxy] at hxyz; exact False.elim (hbot_notMem i₀ (hxyz ▸ hx0))
            · rw [inf_eq_right.mpr hyx] at hxyz; exact False.elim (hyb hxyz)
          · rw [inf_comm x y, hinf_bot y x hy0 hx1] at hxyz
            rcases hsub_or x z hx0 hz0 with hxz | hzx
            · rw [inf_eq_left.mpr hxz] at hxyz; exact False.elim (hbot_notMem i₀ (hxyz.symm ▸ hx0))
            · rw [inf_eq_right.mpr hzx] at hxyz; exact False.elim (hzb hxyz.symm)
        · rcases hy_opp_z with ⟨_, hy1, hz1, _⟩ | ⟨hy1, _, _, hz1⟩
          · rw [hinf_bot x y hx0 hy1] at hxyz
            rcases hsub_or1 x z hx1 hz1 with hxz | hzx
            · rw [inf_eq_left.mpr hxz] at hxyz; exact False.elim (hbot_notMem i₁ (hxyz.symm ▸ hx1))
            · rw [inf_eq_right.mpr hzx] at hxyz; exact False.elim (hzb hxyz.symm)
          · rw [hinf_bot x z hx0 hz1] at hxyz
            rcases hsub_or1 x y hx1 hy1 with hxy | hyx
            · rw [inf_eq_left.mpr hxy] at hxyz; exact False.elim (hbot_notMem i₁ (hxyz ▸ hx1))
            · rw [inf_eq_right.mpr hyx] at hxyz; exact False.elim (hyb hxyz)
        · have hxbot : x = ⊥ := hbot_eq x hx0 hx1; simp [hxbot]
  have hsep : HasSeparatingFiniteQuotients (Biclosed M) := by
    intro x y hxy
    by_cases hax : (simpleRoot i₀ ∈ x.val ↔ simpleRoot i₀ ∈ y.val) ∧
        (simpleRoot i₁ ∈ x.val ↔ simpleRoot i₁ ∈ y.val)
    · have hnot_both : ¬ (simpleRoot i₀ ∈ x.val ∧ simpleRoot i₁ ∈ x.val) := by
        rintro ⟨hx0, hx1⟩; apply hxy; apply Subtype.ext
        rw [mem_all_of_both_axes M hne hcov x hx0 hx1,
          mem_all_of_both_axes M hne hcov y (hax.1.mp hx0) (hax.2.mp hx1)]
      have hnot_neither : ¬ (simpleRoot i₀ ∉ x.val ∧ simpleRoot i₁ ∉ x.val) := by
        rintro ⟨hx0, hx1⟩; apply hxy; apply Subtype.ext
        rw [eq_empty_of_neither_axis M hne hcov x hx0 hx1,
          eq_empty_of_neither_axis M hne hcov y (fun h => hx0 (hax.1.mpr h))
            (fun h => hx1 (hax.2.mpr h))]
      have hchain_sep : ∀ {j₀ j₁ : I} (hjne : j₀ ≠ j₁) (hjcov : ∀ i, i = j₀ ∨ i = j₁),
          simpleRoot j₀ ∈ x.val → simpleRoot j₁ ∉ x.val →
          simpleRoot j₀ ∈ y.val → simpleRoot j₁ ∉ y.val →
          ∃ (k : ℕ) (F : CompleteLattice (Fin k)),
            letI := F
            ∃ f : CompleteLatticeHom (Biclosed M) (Fin k), Function.Surjective f ∧ f x ≠ f y := by
        intro j₀ j₁ hjne hjcov hx0 hx1 hy0 hy1
        have hsSup' : ∀ S : Set (Biclosed M), sSup S = biclosedSup M hjne hjcov S :=
          fun S => (isLUB_biclosedSup M hjne hjcov S).sSup_eq
        have hsInf' : ∀ S : Set (Biclosed M), sInf S = biclosedInf M hjne hjcov S :=
          fun S => (isGLB_biclosedInf M hjne hjcov S).sInf_eq
        have hdiff : ∃ r, (r ∈ x.val ∧ r ∉ y.val) ∨ (r ∈ y.val ∧ r ∉ x.val) := by
          by_contra h; push Not at h
          apply hxy; apply Subtype.ext; ext r
          exact ⟨fun hrx => (h r).1 hrx, fun hry => (h r).2 hry⟩
        obtain ⟨r, hr⟩ := hdiff
        obtain ⟨F5, h5Sup, h5Inf⟩ := exists_n5CompleteLattice
        let f : Biclosed M → Fin 5 := fun B =>
          if simpleRoot j₀ ∈ B.val ∧ simpleRoot j₁ ∈ B.val then 4
          else if simpleRoot j₁ ∈ B.val then 3
          else if simpleRoot j₀ ∈ B.val ∧ r ∈ B.val then 2
          else if simpleRoot j₀ ∈ B.val then 1
          else 0
        have hmem4 : ∀ S, (4 : Fin 5) ∈ f '' S ↔ ∃ B ∈ S, simpleRoot j₀ ∈ B.val ∧ simpleRoot j₁ ∈ B.val := by
          intro S; constructor
          · rintro ⟨B, hBS, hB⟩; refine ⟨B, hBS, ?_⟩; dsimp only [f] at hB
            split_ifs at hB with h01 h1 h0r h0 <;> first | exact h01 | omega
          · rintro ⟨B, hBS, h0, h1⟩; exact ⟨B, hBS, by simp [f, h0, h1]⟩
        have hmem3 : ∀ S, (3 : Fin 5) ∈ f '' S ↔ ∃ B ∈ S, simpleRoot j₀ ∉ B.val ∧ simpleRoot j₁ ∈ B.val := by
          intro S; constructor
          · rintro ⟨B, hBS, hB⟩; refine ⟨B, hBS, ?_⟩; dsimp only [f] at hB
            split_ifs at hB with h01 h1 h0r h0 <;> first | exact ⟨fun h => h01 ⟨h, h1⟩, h1⟩ | omega
          · rintro ⟨B, hBS, h0, h1⟩; exact ⟨B, hBS, by simp [f, h0, h1]⟩
        have hmem2 : ∀ S, (2 : Fin 5) ∈ f '' S ↔ ∃ B ∈ S, simpleRoot j₀ ∈ B.val ∧ simpleRoot j₁ ∉ B.val ∧ r ∈ B.val := by
          intro S; constructor
          · rintro ⟨B, hBS, hB⟩; refine ⟨B, hBS, ?_⟩; dsimp only [f] at hB
            split_ifs at hB with h01 h1 h0r h0 <;> first | exact ⟨h0r.1, h1, h0r.2⟩ | omega
          · rintro ⟨B, hBS, h0, h1, hrm⟩; exact ⟨B, hBS, by simp [f, h0, h1, hrm]⟩
        have hmem1 : ∀ S, (1 : Fin 5) ∈ f '' S ↔ ∃ B ∈ S, simpleRoot j₀ ∈ B.val ∧ simpleRoot j₁ ∉ B.val ∧ r ∉ B.val := by
          intro S; constructor
          · rintro ⟨B, hBS, hB⟩; refine ⟨B, hBS, ?_⟩; dsimp only [f] at hB
            split_ifs at hB with h01 h1 h0r h0 <;> first | exact ⟨h0, h1, fun hrm => h0r ⟨h0, hrm⟩⟩ | omega
          · rintro ⟨B, hBS, h0, h1, hrm⟩; exact ⟨B, hBS, by simp [f, h0, h1, hrm]⟩
        have hmem0 : ∀ S, (0 : Fin 5) ∈ f '' S ↔ ∃ B ∈ S, simpleRoot j₀ ∉ B.val ∧ simpleRoot j₁ ∉ B.val := by
          intro S; constructor
          · rintro ⟨B, hBS, hB⟩; refine ⟨B, hBS, ?_⟩; dsimp only [f] at hB
            split_ifs at hB with h01 h1 h0r h0 <;> first | exact ⟨h0, h1⟩ | omega
          · rintro ⟨B, hBS, h0, h1⟩; exact ⟨B, hBS, by simp [f, h0, h1]⟩
        let hom : @CompleteLatticeHom (Biclosed M) (Fin 5) L F5 :=
          { toFun := f
            map_sInf' := by
              intro S
              rw [hsInf' S, h5Inf]
              unfold biclosedInf
              split_ifs with hbot h1 h0
              · have hcond : (0 : Fin 5) ∈ f '' S ∨ (((1 : Fin 5) ∈ f '' S ∨ (2 : Fin 5) ∈ f '' S) ∧ (3 : Fin 5) ∈ f '' S) := by
                  rcases hbot with ⟨⟨A, hAS, hA0⟩, ⟨B, hBS, hB1⟩⟩
                  by_cases hA1 : simpleRoot j₁ ∈ A.val
                  · by_cases hB0 : simpleRoot j₀ ∈ B.val
                    · by_cases hBr : r ∈ B.val
                      · exact Or.inr ⟨Or.inr ((hmem2 S).mpr ⟨B, hBS, hB0, hB1, hBr⟩), (hmem3 S).mpr ⟨A, hAS, hA0, hA1⟩⟩
                      · exact Or.inr ⟨Or.inl ((hmem1 S).mpr ⟨B, hBS, hB0, hB1, hBr⟩), (hmem3 S).mpr ⟨A, hAS, hA0, hA1⟩⟩
                    · exact Or.inl ((hmem0 S).mpr ⟨B, hBS, hB0, hB1⟩)
                  · exact Or.inl ((hmem0 S).mpr ⟨A, hAS, hA0, hA1⟩)
                have hlhs : f (botBiclosed M) = 0 := by simp [f, botBiclosed]
                rw [hlhs]; unfold n5Inf; rw [if_pos hcond]
              · have hno0 : (0 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem0 S).mp h with ⟨B, hBS, hB0, hB1⟩; exact hbot ⟨⟨B, hBS, hB0⟩, ⟨B, hBS, hB1⟩⟩
                have hno3 : (3 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem3 S).mp h with ⟨B, hBS, hB0, _⟩; exact hbot ⟨⟨B, hBS, hB0⟩, h1⟩
                have hci0 : simpleRoot j₀ ∈ ⋂ B ∈ {B ∈ S | simpleRoot j₁ ∉ B.val}, B.val := by
                  refine Set.mem_iInter₂.mpr fun B hB => ?_
                  by_contra hB0; exact hbot ⟨⟨B, hB.1, hB0⟩, ⟨B, hB.1, hB.2⟩⟩
                have hci1 : simpleRoot j₁ ∉ ⋂ B ∈ {B ∈ S | simpleRoot j₁ ∉ B.val}, B.val := by
                  intro h; rcases h1 with ⟨B, hBS, hB1⟩; exact hB1 (Set.mem_iInter₂.mp h B ⟨hBS, hB1⟩)
                by_cases hmiss : ∃ B ∈ S, simpleRoot j₁ ∉ B.val ∧ r ∉ B.val
                · rcases hmiss with ⟨B, hBS, hB1, hBr⟩
                  have hB0 : simpleRoot j₀ ∈ B.val := by
                    by_contra h0'; exact hbot ⟨⟨B, hBS, h0'⟩, ⟨B, hBS, hB1⟩⟩
                  have hyes1 : (1 : Fin 5) ∈ f '' S := (hmem1 S).mpr ⟨B, hBS, hB0, hB1, hBr⟩
                  have hcir : r ∉ ⋂ B ∈ {B ∈ S | simpleRoot j₁ ∉ B.val}, B.val :=
                    fun h => hBr (Set.mem_iInter₂.mp h B ⟨hBS, hB1⟩)
                  conv_lhs => dsimp only [f]; rw [chainInter_val]; simp only [hci0, hci1, hcir, and_false, if_false, if_true]
                  unfold n5Inf; simp only [hno0, hno3, hyes1, false_or, and_false, if_false, if_true]
                · push Not at hmiss
                  have hno1 : (1 : Fin 5) ∉ f '' S := fun h => by
                    rcases (hmem1 S).mp h with ⟨B, hBS, _, hB1, hBr⟩; exact hBr (hmiss B hBS hB1)
                  rcases h1 with ⟨B, hBS, hB1⟩
                  have hB0 : simpleRoot j₀ ∈ B.val := by
                    by_contra h0'; exact hbot ⟨⟨B, hBS, h0'⟩, ⟨B, hBS, hB1⟩⟩
                  have hyes2 : (2 : Fin 5) ∈ f '' S := (hmem2 S).mpr ⟨B, hBS, hB0, hB1, hmiss B hBS hB1⟩
                  have hcir : r ∈ ⋂ B ∈ {B ∈ S | simpleRoot j₁ ∉ B.val}, B.val :=
                    Set.mem_iInter₂.mpr fun B hB => hmiss B hB.1 hB.2
                  conv_lhs => dsimp only [f]; rw [chainInter_val]; simp only [hci0, hci1, hcir, and_false, and_true, if_false, if_true]
                  unfold n5Inf; simp only [hno0, hno3, hno1, hyes2, false_or, and_false, if_false, if_true]
              · have hno0 : (0 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem0 S).mp h with ⟨B, hBS, _, hB1⟩; exact h1 ⟨B, hBS, hB1⟩
                have hno1 : (1 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem1 S).mp h with ⟨B, hBS, _, hB1, _⟩; exact h1 ⟨B, hBS, hB1⟩
                have hno2 : (2 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem2 S).mp h with ⟨B, hBS, _, hB1, _⟩; exact h1 ⟨B, hBS, hB1⟩
                have hyes3 : (3 : Fin 5) ∈ f '' S := by
                  rcases h0 with ⟨B, hBS, hB0⟩
                  exact (hmem3 S).mpr ⟨B, hBS, hB0, by by_contra hB1; exact h1 ⟨B, hBS, hB1⟩⟩
                have hci0 : simpleRoot j₀ ∉ ⋂ B ∈ {B ∈ S | simpleRoot j₀ ∉ B.val}, B.val := by
                  intro h; rcases h0 with ⟨B, hBS, hB0⟩; exact hB0 (Set.mem_iInter₂.mp h B ⟨hBS, hB0⟩)
                have hci1 : simpleRoot j₁ ∈ ⋂ B ∈ {B ∈ S | simpleRoot j₀ ∉ B.val}, B.val := by
                  refine Set.mem_iInter₂.mpr fun B hB => ?_
                  by_contra hB1; exact h1 ⟨B, hB.1, hB1⟩
                conv_lhs => dsimp only [f]; rw [chainInter_val]; simp only [hci0, hci1, false_and, if_false, if_true]
                unfold n5Inf; simp only [hno0, hno1, hno2, hyes3, false_or, false_and, if_false, if_true]
              · have hno0 : (0 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem0 S).mp h with ⟨B, hBS, hB0, _⟩; exact h0 ⟨B, hBS, hB0⟩
                have hno1 : (1 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem1 S).mp h with ⟨B, hBS, _, hB1, _⟩; exact h1 ⟨B, hBS, hB1⟩
                have hno2 : (2 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem2 S).mp h with ⟨B, hBS, _, hB1, _⟩; exact h1 ⟨B, hBS, hB1⟩
                have hno3 : (3 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem3 S).mp h with ⟨B, hBS, hB0, _⟩; exact h0 ⟨B, hBS, hB0⟩
                have hlhs : f (topBiclosed M) = 4 := by
                  simp [f, topBiclosed, simpleRoot_mem_positiveRoots]
                rw [hlhs]; unfold n5Inf; simp only [hno0, hno1, hno2, hno3, false_or, false_and, if_false]
            map_sSup' := by
              intro S
              rw [hsSup' S, h5Sup]
              unfold biclosedSup
              split_ifs with htop h0 h1
              · have hcond : (4 : Fin 5) ∈ f '' S ∨ (((1 : Fin 5) ∈ f '' S ∨ (2 : Fin 5) ∈ f '' S) ∧ (3 : Fin 5) ∈ f '' S) := by
                  rcases htop with ⟨⟨A, hAS, hA0⟩, ⟨B, hBS, hB1⟩⟩
                  by_cases hA1 : simpleRoot j₁ ∈ A.val
                  · exact Or.inl ((hmem4 S).mpr ⟨A, hAS, hA0, hA1⟩)
                  · by_cases hB0 : simpleRoot j₀ ∈ B.val
                    · exact Or.inl ((hmem4 S).mpr ⟨B, hBS, hB0, hB1⟩)
                    · by_cases hAr : r ∈ A.val
                      · exact Or.inr ⟨Or.inr ((hmem2 S).mpr ⟨A, hAS, hA0, hA1, hAr⟩), (hmem3 S).mpr ⟨B, hBS, hB0, hB1⟩⟩
                      · exact Or.inr ⟨Or.inl ((hmem1 S).mpr ⟨A, hAS, hA0, hA1, hAr⟩), (hmem3 S).mpr ⟨B, hBS, hB0, hB1⟩⟩
                have hlhs : f (topBiclosed M) = 4 := by
                  simp [f, topBiclosed, simpleRoot_mem_positiveRoots]
                rw [hlhs]; unfold n5Sup; rw [if_pos hcond]
              · have hno4 : (4 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem4 S).mp h with ⟨B, hBS, hB0, hB1⟩; exact htop ⟨⟨B, hBS, hB0⟩, ⟨B, hBS, hB1⟩⟩
                have hno3 : (3 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem3 S).mp h with ⟨B, hBS, _, hB1⟩; exact htop ⟨h0, ⟨B, hBS, hB1⟩⟩
                have hcu0 : simpleRoot j₀ ∈ ⋃ B ∈ {B ∈ S | simpleRoot j₀ ∈ B.val}, B.val := by
                  rcases h0 with ⟨B, hBS, hB0⟩; exact Set.mem_iUnion₂.mpr ⟨B, ⟨hBS, hB0⟩, hB0⟩
                have hcu1 : simpleRoot j₁ ∉ ⋃ B ∈ {B ∈ S | simpleRoot j₀ ∈ B.val}, B.val := by
                  intro h; rcases Set.mem_iUnion₂.mp h with ⟨B, ⟨hBS, hB0⟩, hB1⟩
                  exact htop ⟨⟨B, hBS, hB0⟩, ⟨B, hBS, hB1⟩⟩
                by_cases hhit : ∃ B ∈ S, simpleRoot j₀ ∈ B.val ∧ r ∈ B.val
                · rcases hhit with ⟨B, hBS, hB0, hBr⟩
                  have hB1 : simpleRoot j₁ ∉ B.val := fun h => htop ⟨⟨B, hBS, hB0⟩, ⟨B, hBS, h⟩⟩
                  have hyes2 : (2 : Fin 5) ∈ f '' S := (hmem2 S).mpr ⟨B, hBS, hB0, hB1, hBr⟩
                  have hcur : r ∈ ⋃ B ∈ {B ∈ S | simpleRoot j₀ ∈ B.val}, B.val :=
                    Set.mem_iUnion₂.mpr ⟨B, ⟨hBS, hB0⟩, hBr⟩
                  conv_lhs => dsimp only [f]; rw [chainUnion_val]; simp only [hcu0, hcu1, hcur, and_false, and_true, if_false, if_true]
                  unfold n5Sup; simp only [hno4, hno3, hyes2, false_or, and_false, if_false, if_true]
                · push Not at hhit
                  have hno2 : (2 : Fin 5) ∉ f '' S := fun h => by
                    rcases (hmem2 S).mp h with ⟨B, hBS, hB0, _, hBr⟩; exact hhit B hBS hB0 hBr
                  rcases h0 with ⟨B, hBS, hB0⟩
                  have hB1 : simpleRoot j₁ ∉ B.val := fun h => htop ⟨⟨B, hBS, hB0⟩, ⟨B, hBS, h⟩⟩
                  have hyes1 : (1 : Fin 5) ∈ f '' S := (hmem1 S).mpr ⟨B, hBS, hB0, hB1, hhit B hBS hB0⟩
                  have hcur : r ∉ ⋃ B ∈ {B ∈ S | simpleRoot j₀ ∈ B.val}, B.val := by
                    intro h; rcases Set.mem_iUnion₂.mp h with ⟨A, ⟨hAS, hA0⟩, hAr⟩
                    exact hhit A hAS hA0 hAr
                  conv_lhs => dsimp only [f]; rw [chainUnion_val]; simp only [hcu0, hcu1, hcur, and_false, if_false, if_true]
                  unfold n5Sup; simp only [hno4, hno3, hno2, hyes1, false_or, and_false, if_false, if_true]
              · have hno4 : (4 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem4 S).mp h with ⟨B, hBS, hB0, _⟩; exact h0 ⟨B, hBS, hB0⟩
                have hno1 : (1 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem1 S).mp h with ⟨B, hBS, hB0, _, _⟩; exact h0 ⟨B, hBS, hB0⟩
                have hno2 : (2 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem2 S).mp h with ⟨B, hBS, hB0, _, _⟩; exact h0 ⟨B, hBS, hB0⟩
                have hyes3 : (3 : Fin 5) ∈ f '' S := by
                  rcases h1 with ⟨B, hBS, hB1⟩
                  exact (hmem3 S).mpr ⟨B, hBS, fun hB0 => h0 ⟨B, hBS, hB0⟩, hB1⟩
                have hcu0 : simpleRoot j₀ ∉ ⋃ B ∈ {B ∈ S | simpleRoot j₁ ∈ B.val}, B.val := by
                  intro h; rcases Set.mem_iUnion₂.mp h with ⟨B, ⟨hBS, _⟩, hB0⟩; exact h0 ⟨B, hBS, hB0⟩
                have hcu1 : simpleRoot j₁ ∈ ⋃ B ∈ {B ∈ S | simpleRoot j₁ ∈ B.val}, B.val := by
                  rcases h1 with ⟨B, hBS, hB1⟩; exact Set.mem_iUnion₂.mpr ⟨B, ⟨hBS, hB1⟩, hB1⟩
                conv_lhs => dsimp only [f]; rw [chainUnion_val]; simp only [hcu0, hcu1, false_and, if_false, if_true]
                unfold n5Sup; simp only [hno4, hno1, hno2, hyes3, false_or, false_and, if_false, if_true]
              · have hno4 : (4 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem4 S).mp h with ⟨B, hBS, hB0, _⟩; exact h0 ⟨B, hBS, hB0⟩
                have hno3 : (3 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem3 S).mp h with ⟨B, hBS, _, hB1⟩; exact h1 ⟨B, hBS, hB1⟩
                have hno2 : (2 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem2 S).mp h with ⟨B, hBS, hB0, _, _⟩; exact h0 ⟨B, hBS, hB0⟩
                have hno1 : (1 : Fin 5) ∉ f '' S := fun h => by
                  rcases (hmem1 S).mp h with ⟨B, hBS, hB0, _, _⟩; exact h0 ⟨B, hBS, hB0⟩
                have hlhs : f (botBiclosed M) = 0 := by simp [f, botBiclosed]
                rw [hlhs]; unfold n5Sup; simp only [hno4, hno3, hno2, hno1, false_or, false_and, if_false] }
        refine ⟨5, F5, ?_⟩
        refine ⟨hom, ?_, ?_⟩
        · intro k; fin_cases k
          · exact ⟨botBiclosed M, by simp [hom, f, botBiclosed]⟩
          · rcases hr with ⟨hrx, hry⟩ | ⟨hry, hrx⟩
            · exact ⟨y, by simp [hom, f, hy0, hy1, hry]⟩
            · exact ⟨x, by simp [hom, f, hx0, hx1, hrx]⟩
          · rcases hr with ⟨hrx, hry⟩ | ⟨hry, hrx⟩
            · exact ⟨x, by simp [hom, f, hx0, hx1, hrx]⟩
            · exact ⟨y, by simp [hom, f, hy0, hy1, hry]⟩
          · exact ⟨axisBiclosed M j₁ j₀ hjne.symm, by
              simp [hom, f, axisBiclosed_mem_self, axisBiclosed_notMem_other]⟩
          · exact ⟨topBiclosed M, by simp [hom, f, topBiclosed, simpleRoot_mem_positiveRoots]⟩
        · rcases hr with ⟨hrx, hry⟩ | ⟨hry, hrx⟩
          · have hfx : hom x = 2 := by simp [hom, f, hx0, hx1, hrx]
            have hfy : hom y = 1 := by simp [hom, f, hy0, hy1, hry]
            rw [hfx, hfy]; decide
          · have hfx : hom x = 1 := by simp [hom, f, hx0, hx1, hrx]
            have hfy : hom y = 2 := by simp [hom, f, hy0, hy1, hry]
            rw [hfx, hfy]; decide
      by_cases hx0 : simpleRoot i₀ ∈ x.val
      · have hx1 : simpleRoot i₁ ∉ x.val := fun h => hnot_both ⟨hx0, h⟩
        exact hchain_sep hne hcov hx0 hx1 (hax.1.mp hx0) (fun h => hx1 (hax.2.mpr h))
      · have hx1 : simpleRoot i₁ ∈ x.val := by by_contra h; exact hnot_neither ⟨hx0, h⟩
        exact hchain_sep hne.symm (fun i => (hcov i).symm) hx1 hx0
          (hax.2.mp hx1) (fun h => hx0 (hax.1.mpr h))
    · obtain ⟨F4, h4Sup, h4Inf⟩ := exists_m2CompleteLattice
      let f : Biclosed M → Fin 4 := fun B =>
        if simpleRoot i₀ ∈ B.val ∧ simpleRoot i₁ ∈ B.val then 3
        else if simpleRoot i₀ ∈ B.val then 1
        else if simpleRoot i₁ ∈ B.val then 2
        else 0
      have hmem3 : ∀ S, (3 : Fin 4) ∈ f '' S ↔ ∃ B ∈ S, simpleRoot i₀ ∈ B.val ∧ simpleRoot i₁ ∈ B.val := by
        intro S; constructor
        · rintro ⟨B, hBS, hB⟩; refine ⟨B, hBS, ?_⟩; dsimp only [f] at hB
          split_ifs at hB with h01 h0 h1 <;> first | exact h01 | omega
        · rintro ⟨B, hBS, h0, h1⟩; exact ⟨B, hBS, by simp [f, h0, h1]⟩
      have hmem1 : ∀ S, (1 : Fin 4) ∈ f '' S ↔ ∃ B ∈ S, simpleRoot i₀ ∈ B.val ∧ simpleRoot i₁ ∉ B.val := by
        intro S; constructor
        · rintro ⟨B, hBS, hB⟩; refine ⟨B, hBS, ?_⟩; dsimp only [f] at hB
          split_ifs at hB with h01 h0 h1 <;> first | exact ⟨h0, fun h => h01 ⟨h0, h⟩⟩ | omega
        · rintro ⟨B, hBS, h0, h1⟩; exact ⟨B, hBS, by simp [f, h0, h1]⟩
      have hmem2 : ∀ S, (2 : Fin 4) ∈ f '' S ↔ ∃ B ∈ S, simpleRoot i₀ ∉ B.val ∧ simpleRoot i₁ ∈ B.val := by
        intro S; constructor
        · rintro ⟨B, hBS, hB⟩; refine ⟨B, hBS, ?_⟩; dsimp only [f] at hB
          split_ifs at hB with h01 h0 h1 <;> first | exact ⟨h0, h1⟩ | omega
        · rintro ⟨B, hBS, h0, h1⟩; exact ⟨B, hBS, by simp [f, h0, h1]⟩
      have hmem0 : ∀ S, (0 : Fin 4) ∈ f '' S ↔ ∃ B ∈ S, simpleRoot i₀ ∉ B.val ∧ simpleRoot i₁ ∉ B.val := by
        intro S; constructor
        · rintro ⟨B, hBS, hB⟩; refine ⟨B, hBS, ?_⟩; dsimp only [f] at hB
          split_ifs at hB with h01 h0 h1 <;> first | exact ⟨h0, h1⟩ | omega
        · rintro ⟨B, hBS, h0, h1⟩; exact ⟨B, hBS, by simp [f, h0, h1]⟩
      let hom : @CompleteLatticeHom (Biclosed M) (Fin 4) L F4 :=
        { toFun := f
          map_sInf' := by
            intro S
            rw [hsInf_eq S, h4Inf]
            unfold biclosedInf
            split_ifs with hbot h1 h0
            · have hcond : (0 : Fin 4) ∈ f '' S ∨ ((1 : Fin 4) ∈ f '' S ∧ (2 : Fin 4) ∈ f '' S) := by
                rcases hbot with ⟨⟨A, hAS, hA0⟩, ⟨B, hBS, hB1⟩⟩
                by_cases hA1 : simpleRoot i₁ ∈ A.val
                · by_cases hB0 : simpleRoot i₀ ∈ B.val
                  · exact Or.inr ⟨(hmem1 S).mpr ⟨B, hBS, hB0, hB1⟩, (hmem2 S).mpr ⟨A, hAS, hA0, hA1⟩⟩
                  · exact Or.inl ((hmem0 S).mpr ⟨B, hBS, hB0, hB1⟩)
                · exact Or.inl ((hmem0 S).mpr ⟨A, hAS, hA0, hA1⟩)
              have hlhs : f (botBiclosed M) = 0 := by simp [f, botBiclosed]
              rw [hlhs]; unfold m2Inf; rw [if_pos hcond]
            · have hno0 : (0 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem0 S).mp h with ⟨B, hBS, hB0, hB1⟩; exact hbot ⟨⟨B, hBS, hB0⟩, ⟨B, hBS, hB1⟩⟩
              have hno2 : (2 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem2 S).mp h with ⟨B, hBS, hB0, _⟩; exact hbot ⟨⟨B, hBS, hB0⟩, h1⟩
              have hyes1 : (1 : Fin 4) ∈ f '' S := by
                rcases h1 with ⟨B, hBS, hB1⟩
                exact (hmem1 S).mpr ⟨B, hBS, by by_contra hB0; exact hbot ⟨⟨B, hBS, hB0⟩, ⟨B, hBS, hB1⟩⟩, hB1⟩
              have hci0 : simpleRoot i₀ ∈ ⋂ B ∈ {B ∈ S | simpleRoot i₁ ∉ B.val}, B.val := by
                refine Set.mem_iInter₂.mpr fun B hB => ?_
                by_contra hB0; exact hbot ⟨⟨B, hB.1, hB0⟩, ⟨B, hB.1, hB.2⟩⟩
              have hci1 : simpleRoot i₁ ∉ ⋂ B ∈ {B ∈ S | simpleRoot i₁ ∉ B.val}, B.val := by
                intro h; rcases h1 with ⟨B, hBS, hB1⟩; exact hB1 (Set.mem_iInter₂.mp h B ⟨hBS, hB1⟩)
              conv_lhs => dsimp only [f]; rw [chainInter_val]; simp only [hci0, hci1, and_false, if_false, if_true]
              unfold m2Inf; simp only [hno0, hno2, hyes1, false_or, and_false, if_false, if_true]
            · have hno0 : (0 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem0 S).mp h with ⟨B, hBS, _, hB1⟩; exact h1 ⟨B, hBS, hB1⟩
              have hno1 : (1 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem1 S).mp h with ⟨B, hBS, _, hB1⟩; exact h1 ⟨B, hBS, hB1⟩
              have hyes2 : (2 : Fin 4) ∈ f '' S := by
                rcases h0 with ⟨B, hBS, hB0⟩
                exact (hmem2 S).mpr ⟨B, hBS, hB0, by by_contra hB1; exact h1 ⟨B, hBS, hB1⟩⟩
              have hci0 : simpleRoot i₀ ∉ ⋂ B ∈ {B ∈ S | simpleRoot i₀ ∉ B.val}, B.val := by
                intro h; rcases h0 with ⟨B, hBS, hB0⟩; exact hB0 (Set.mem_iInter₂.mp h B ⟨hBS, hB0⟩)
              have hci1 : simpleRoot i₁ ∈ ⋂ B ∈ {B ∈ S | simpleRoot i₀ ∉ B.val}, B.val := by
                refine Set.mem_iInter₂.mpr fun B hB => ?_
                by_contra hB1; exact h1 ⟨B, hB.1, hB1⟩
              conv_lhs => dsimp only [f]; rw [chainInter_val]; simp only [hci0, hci1, false_and, if_false, if_true]
              unfold m2Inf; simp only [hno0, hno1, hyes2, false_or, false_and, if_false, if_true]
            · have hno0 : (0 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem0 S).mp h with ⟨B, hBS, hB0, _⟩; exact h0 ⟨B, hBS, hB0⟩
              have hno1 : (1 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem1 S).mp h with ⟨B, hBS, _, hB1⟩; exact h1 ⟨B, hBS, hB1⟩
              have hno2 : (2 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem2 S).mp h with ⟨B, hBS, hB0, _⟩; exact h0 ⟨B, hBS, hB0⟩
              have hlhs : f (topBiclosed M) = 3 := by
                simp [f, topBiclosed, simpleRoot_mem_positiveRoots]
              rw [hlhs]; unfold m2Inf; simp only [hno0, hno1, hno2, false_or, false_and, if_false]
          map_sSup' := by
            intro S
            rw [hsSup_eq S, h4Sup]
            unfold biclosedSup
            split_ifs with htop h0 h1
            · have hcond : (3 : Fin 4) ∈ f '' S ∨ ((1 : Fin 4) ∈ f '' S ∧ (2 : Fin 4) ∈ f '' S) := by
                rcases htop with ⟨⟨A, hAS, hA0⟩, ⟨B, hBS, hB1⟩⟩
                by_cases hA1 : simpleRoot i₁ ∈ A.val
                · exact Or.inl ((hmem3 S).mpr ⟨A, hAS, hA0, hA1⟩)
                · by_cases hB0 : simpleRoot i₀ ∈ B.val
                  · exact Or.inl ((hmem3 S).mpr ⟨B, hBS, hB0, hB1⟩)
                  · exact Or.inr ⟨(hmem1 S).mpr ⟨A, hAS, hA0, hA1⟩, (hmem2 S).mpr ⟨B, hBS, hB0, hB1⟩⟩
              have hlhs : f (topBiclosed M) = 3 := by
                simp [f, topBiclosed, simpleRoot_mem_positiveRoots]
              rw [hlhs]; unfold m2Sup; rw [if_pos hcond]
            · have hno3 : (3 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem3 S).mp h with ⟨B, hBS, hB0, hB1⟩; exact htop ⟨⟨B, hBS, hB0⟩, ⟨B, hBS, hB1⟩⟩
              have hno2 : (2 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem2 S).mp h with ⟨B, hBS, _, hB1⟩; exact htop ⟨h0, ⟨B, hBS, hB1⟩⟩
              have hyes1 : (1 : Fin 4) ∈ f '' S := by
                rcases h0 with ⟨B, hBS, hB0⟩
                exact (hmem1 S).mpr ⟨B, hBS, hB0, fun hB1 => htop ⟨⟨B, hBS, hB0⟩, ⟨B, hBS, hB1⟩⟩⟩
              have hcu0 : simpleRoot i₀ ∈ ⋃ B ∈ {B ∈ S | simpleRoot i₀ ∈ B.val}, B.val := by
                rcases h0 with ⟨B, hBS, hB0⟩; exact Set.mem_iUnion₂.mpr ⟨B, ⟨hBS, hB0⟩, hB0⟩
              have hcu1 : simpleRoot i₁ ∉ ⋃ B ∈ {B ∈ S | simpleRoot i₀ ∈ B.val}, B.val := by
                intro h; rcases Set.mem_iUnion₂.mp h with ⟨B, ⟨hBS, hB0⟩, hB1⟩
                exact htop ⟨⟨B, hBS, hB0⟩, ⟨B, hBS, hB1⟩⟩
              conv_lhs => dsimp only [f]; rw [chainUnion_val]; simp only [hcu0, hcu1, and_false, if_false, if_true]
              unfold m2Sup; simp only [hno3, hno2, hyes1, false_or, and_false, if_false, if_true]
            · have hno3 : (3 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem3 S).mp h with ⟨B, hBS, hB0, _⟩; exact h0 ⟨B, hBS, hB0⟩
              have hno1 : (1 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem1 S).mp h with ⟨B, hBS, hB0, _⟩; exact h0 ⟨B, hBS, hB0⟩
              have hyes2 : (2 : Fin 4) ∈ f '' S := by
                rcases h1 with ⟨B, hBS, hB1⟩
                exact (hmem2 S).mpr ⟨B, hBS, fun hB0 => h0 ⟨B, hBS, hB0⟩, hB1⟩
              have hcu0 : simpleRoot i₀ ∉ ⋃ B ∈ {B ∈ S | simpleRoot i₁ ∈ B.val}, B.val := by
                intro h; rcases Set.mem_iUnion₂.mp h with ⟨B, ⟨hBS, _⟩, hB0⟩; exact h0 ⟨B, hBS, hB0⟩
              have hcu1 : simpleRoot i₁ ∈ ⋃ B ∈ {B ∈ S | simpleRoot i₁ ∈ B.val}, B.val := by
                rcases h1 with ⟨B, hBS, hB1⟩; exact Set.mem_iUnion₂.mpr ⟨B, ⟨hBS, hB1⟩, hB1⟩
              conv_lhs => dsimp only [f]; rw [chainUnion_val]; simp only [hcu0, hcu1, false_and, if_false, if_true]
              unfold m2Sup; simp only [hno3, hno1, hyes2, false_or, false_and, if_false, if_true]
            · have hno3 : (3 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem3 S).mp h with ⟨B, hBS, hB0, _⟩; exact h0 ⟨B, hBS, hB0⟩
              have hno1 : (1 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem1 S).mp h with ⟨B, hBS, hB0, _⟩; exact h0 ⟨B, hBS, hB0⟩
              have hno2 : (2 : Fin 4) ∉ f '' S := fun h => by
                rcases (hmem2 S).mp h with ⟨B, hBS, _, hB1⟩; exact h1 ⟨B, hBS, hB1⟩
              have hlhs : f (botBiclosed M) = 0 := by simp [f, botBiclosed]
              rw [hlhs]; unfold m2Sup; simp only [hno3, hno1, hno2, false_or, false_and, if_false] }
      refine ⟨4, F4, ?_⟩
      refine ⟨hom, ?_, ?_⟩
      · intro k; fin_cases k
        · exact ⟨botBiclosed M, by simp [hom, f, botBiclosed]⟩
        · exact ⟨axisBiclosed M i₀ i₁ hne, by
            simp [hom, f, axisBiclosed_mem_self, axisBiclosed_notMem_other]⟩
        · exact ⟨axisBiclosed M i₁ i₀ hne.symm, by
            simp [hom, f, axisBiclosed_mem_self, axisBiclosed_notMem_other]⟩
        · exact ⟨topBiclosed M, by simp [hom, f, topBiclosed, simpleRoot_mem_positiveRoots]⟩
      · change f x ≠ f y
        dsimp only [f]
        by_cases hx0 : simpleRoot i₀ ∈ x.val <;> by_cases hx1 : simpleRoot i₁ ∈ x.val <;>
          by_cases hy0 : simpleRoot i₀ ∈ y.val <;> by_cases hy1 : simpleRoot i₁ ∈ y.val <;>
          simp_all
  exact ⟨L, fun _ _ => Iff.rfl, hsd, hsep⟩

end RankTwoCore

/-! ### Part 4: Main Theorem for All Coxeter Matrices of Rank ≤ 2 (`Fintype.card I ≤ 2`) -/

/-- Uniform complete semidistributive profinite extended weak order for EVERY Coxeter matrix
of rank `≤ 2` (`I_2(m)` for all `2 ≤ m ≤ ∞`, plus ranks `0` and `1`). -/
theorem rank_le_two_biclosed (I : Type) [Fintype I] (hcard : Fintype.card I ≤ 2)
    (M : CoxeterMatrix I) :
    ∃ L : CompleteLattice (Biclosed M),
      (∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  classical
  have hcases : Fintype.card I = 0 ∨ Fintype.card I = 1 ∨ Fintype.card I = 2 := by omega
  rcases hcases with h0 | h1 | h2
  · have hempty : IsEmpty I := Fintype.card_eq_zero_iff.mp h0
    have hsub : Subsingleton (Biclosed M) := by
      constructor; intro a b; apply Subtype.ext; ext v
      have hv_not : ∀ u : RootSpace I, u ∉ positiveRoots M := by
        rintro u ⟨_, i, _⟩; exact hempty.false i
      exact ⟨fun h => False.elim (hv_not v (a.property.1 h)),
             fun h => False.elim (hv_not v (b.property.1 h))⟩
    let bot0 : Biclosed M := botBiclosed M
    let : SupSet (Biclosed M) := ⟨fun _ => bot0⟩
    have hLUB : ∀ S : Set (Biclosed M), IsLUB S bot0 := fun S =>
      ⟨fun a _ => by rw [Subsingleton.elim a bot0], fun b _ => by rw [Subsingleton.elim bot0 b]⟩
    let L : CompleteLattice (Biclosed M) := completeLatticeOfSup (Biclosed M) hLUB
    refine ⟨L, fun _ _ => Iff.rfl, ⟨fun x y z _ => Subsingleton.elim _ _,
      fun x y z _ => Subsingleton.elim _ _⟩, fun x y hxy => False.elim (hxy (Subsingleton.elim x y))⟩
  · obtain ⟨i₀, hi₀⟩ := Fintype.card_eq_one_iff.mp h1
    have honly : ∀ v ∈ positiveRoots M, v = v i₀ • simpleRoot i₀ ∧ 0 < v i₀ := by
      intro v hv
      have hvec : v = v i₀ • simpleRoot i₀ := by
        ext i; rw [hi₀ i]
        rw [Finsupp.smul_apply, smul_eq_mul, simpleRoot_eq_single, Finsupp.single_eq_same, mul_one]
      have hpos : 0 < v i₀ := by
        refine lt_of_le_of_ne (hv.1 i₀) (Ne.symm fun hz => ne_zero_of_mem_positiveRoots hv ?_)
        rw [hvec, hz, zero_smul]
      exact ⟨hvec, hpos⟩
    have htwo : ∀ B : Biclosed M, B = botBiclosed M ∨ B = topBiclosed M := by
      intro B
      by_cases hm : simpleRoot i₀ ∈ B.val
      · right; apply Subtype.ext; apply Set.Subset.antisymm B.property.1
        intro v hv
        obtain ⟨hvec, _⟩ := honly v hv
        have heq : v i₀ • simpleRoot i₀ + (0 : ℝ) • simpleRoot i₀ = v := by
          simpa using hvec.symm
        exact heq ▸ B.property.2.1 _ _ hm hm (v i₀) 0 (hv.1 i₀) le_rfl (heq.symm ▸ hv)
      · left; apply Subtype.ext; apply Set.eq_empty_of_forall_notMem
        intro v hv
        obtain ⟨hvec, hpos⟩ := honly v (B.property.1 hv)
        have heq : (v i₀)⁻¹ • v + (0 : ℝ) • v = simpleRoot i₀ := by
          rw [zero_smul, add_zero]
          calc (v i₀)⁻¹ • v = (v i₀)⁻¹ • (v i₀ • simpleRoot i₀) := congrArg ((v i₀)⁻¹ • ·) hvec
          _ = ((v i₀)⁻¹ * v i₀) • simpleRoot i₀ := smul_smul _ _ _
          _ = simpleRoot i₀ := by rw [inv_mul_cancel₀ hpos.ne', one_smul]
        exact hm (heq ▸ B.property.2.1 _ _ hv hv (v i₀)⁻¹ 0 (inv_nonneg.mpr hpos.le) le_rfl
          (heq.symm ▸ simpleRoot_mem_positiveRoots M i₀))
    let bSup : Set (Biclosed M) → Biclosed M := fun S =>
      if simpleRoot i₀ ∈ ⋃ B ∈ S, B.val then topBiclosed M else botBiclosed M
    have hLUB : ∀ S : Set (Biclosed M), IsLUB S (bSup S) := by
      intro S; constructor
      · intro B hBS
        change B.val ⊆ (bSup S).val
        unfold bSup
        rcases htwo B with rfl | rfl
        · exact Set.empty_subset _
        · have hmem : simpleRoot i₀ ∈ ⋃ A ∈ S, A.val :=
            Set.mem_iUnion₂.mpr ⟨topBiclosed M, hBS, simpleRoot_mem_positiveRoots M i₀⟩
          rw [if_pos hmem]
      · intro U hU
        change (bSup S).val ⊆ U.val
        unfold bSup
        split_ifs with hmem
        · rcases Set.mem_iUnion₂.mp hmem with ⟨B, hBS, hB0⟩
          rcases htwo B with rfl | rfl
          · exact False.elim hB0
          · exact hU hBS
        · exact Set.empty_subset _
    let : SupSet (Biclosed M) := ⟨bSup⟩
    let L : CompleteLattice (Biclosed M) := completeLatticeOfSup (Biclosed M) hLUB
    have hbot_eq : (⊥ : Biclosed M) = botBiclosed M := le_antisymm (by
      change (⊥ : Biclosed M).val ⊆ ∅
      exact (show (⊥ : Biclosed M) ≤ botBiclosed M from bot_le)) (Set.empty_subset _)
    have htop_eq : (⊤ : Biclosed M) = topBiclosed M := le_antisymm
      (show (⊤ : Biclosed M).val ⊆ positiveRoots M from (⊤ : Biclosed M).property.1)
      (show topBiclosed M ≤ ⊤ from le_top)
    have htwo' : ∀ B : Biclosed M, B = ⊥ ∨ B = ⊤ :=
      fun B => (htwo B).imp (·.trans hbot_eq.symm) (·.trans htop_eq.symm)
    refine ⟨L, fun _ _ => Iff.rfl, ⟨?_, ?_⟩, ?_⟩
    · intro x y z hxyz
      rcases htwo' x with rfl | rfl <;> rcases htwo' y with rfl | rfl <;> rcases htwo' z with rfl | rfl <;>
        simp_all
    · intro x y z hxyz
      rcases htwo' x with rfl | rfl <;> rcases htwo' y with rfl | rfl <;> rcases htwo' z with rfl | rfl <;>
        simp_all
    · intro x y hxy
      let f : Biclosed M → Fin 2 := fun B => if simpleRoot i₀ ∈ B.val then 1 else 0
      let F2 : CompleteLattice (Fin 2) := inferInstance
      let hhom : CompleteLatticeHom (Biclosed M) (Fin 2) :=
        { toFun := f
          map_sInf' := by
            intro S
            have hS : sInf S = (if ∃ B ∈ S, B = botBiclosed M then botBiclosed M else topBiclosed M) := by
              apply IsGLB.sInf_eq; constructor
              · intro B hBS
                split_ifs with hb
                · exact Set.empty_subset _
                · rcases htwo B with rfl | rfl
                  · exact False.elim (hb ⟨botBiclosed M, hBS, rfl⟩)
                  · exact Set.Subset.rfl
              · intro U hU
                split_ifs with hb
                · rcases hb with ⟨B, hBS, rfl⟩; exact hU hBS
                · exact U.property.1
            rw [hS]
            split_ifs with hb
            · rcases hb with ⟨B, hBS, rfl⟩
              have h0 : (0 : Fin 2) ∈ f '' S := ⟨botBiclosed M, hBS, by simp [f, botBiclosed]⟩
              have hinf0 : sInf (f '' S) = 0 := le_antisymm (sInf_le h0) (Fin.zero_le _)
              simp [f, botBiclosed, hinf0]
            · have hsub1 : ∀ a ∈ f '' S, a = (1 : Fin 2) := by
                rintro _ ⟨B, hBS, rfl⟩
                rcases htwo B with rfl | rfl
                · exact False.elim (hb ⟨botBiclosed M, hBS, rfl⟩)
                · simp [f, topBiclosed, simpleRoot_mem_positiveRoots]
              have hinf1 : sInf (f '' S) = 1 :=
                le_antisymm le_top (le_sInf fun a ha => by rw [hsub1 a ha])
              simp [f, topBiclosed, simpleRoot_mem_positiveRoots, hinf1]
          map_sSup' := by
            intro S
            have hS : sSup S = bSup S := (hLUB S).sSup_eq
            rw [hS]; unfold bSup
            split_ifs with ht
            · rcases Set.mem_iUnion₂.mp ht with ⟨B, hBS, hB0⟩
              have h1m : (1 : Fin 2) ∈ f '' S := ⟨B, hBS, by simp [f, hB0]⟩
              have hsup1 : sSup (f '' S) = 1 := le_antisymm le_top (le_sSup h1m)
              simp [f, topBiclosed, simpleRoot_mem_positiveRoots, hsup1]
            · have hsub0 : ∀ a ∈ f '' S, a = (0 : Fin 2) := by
                rintro _ ⟨B, hBS, rfl⟩
                have hB0 : simpleRoot i₀ ∉ B.val := fun h => ht (Set.mem_iUnion₂.mpr ⟨B, hBS, h⟩)
                simp [f, hB0]
              have hsup0 : sSup (f '' S) = 0 :=
                le_antisymm (sSup_le fun a ha => by rw [hsub0 a ha]) (Fin.zero_le _)
              simp [f, botBiclosed, hsup0] }
      refine ⟨2, F2, hhom, ?_, ?_⟩
      · intro k; fin_cases k
        · exact ⟨botBiclosed M, by simp [hhom, f, botBiclosed]⟩
        · exact ⟨topBiclosed M, by simp [hhom, f, topBiclosed, simpleRoot_mem_positiveRoots]⟩
      · rcases htwo x with rfl | rfl <;> rcases htwo y with rfl | rfl
        · exact False.elim (hxy rfl)
        · simp [hhom, f, botBiclosed, topBiclosed, simpleRoot_mem_positiveRoots]
        · simp [hhom, f, botBiclosed, topBiclosed, simpleRoot_mem_positiveRoots]
        · exact False.elim (hxy rfl)
  · obtain ⟨i₀, i₁, hne, hcov⟩ := Finset.card_eq_two.mp (show Finset.univ.card = 2 from h2)
    have hcov' : ∀ i : I, i = i₀ ∨ i = i₁ := fun i => by
      have : i ∈ ({i₀, i₁} : Finset I) := by rw [← hcov]; exact Finset.mem_univ i
      simpa using this
    exact rankTwo_main M hne hcov'

/-- Same uniform rank-≤2 theorem phrased with `[Finite I]` and `Nat.card I ≤ 2`,
matching the finite-rank hypothesis interface directly. -/
theorem rank_le_two_biclosed_finite (I : Type) [Finite I] (hcard : Nat.card I ≤ 2)
    (M : CoxeterMatrix I) :
    ∃ L : CompleteLattice (Biclosed M),
      (∀ a b : Biclosed M, L.le a b ↔ a.val ⊆ b.val) ∧
        @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  have : Fintype I := Fintype.ofFinite I
  rw [Nat.card_eq_fintype_card] at hcard
  exact rank_le_two_biclosed I hcard M

end RankTwoBiclosed222

end

namespace Refinement222

/-- An observation is exact if equality is a lattice congruence with
interval fibers and the observed operations obey both semidistributive
laws. No order on the observation space is specified. -/
structure Exact {A B : Type} [Lattice A] (p : A → B) : Prop where
  join : ∀ {w x y z : A}, p w = p x → p y = p z → p (w ⊔ y) = p (x ⊔ z)
  meet : ∀ {w x y z : A}, p w = p x → p y = p z → p (w ⊓ y) = p (x ⊓ z)
  interval : ∀ x, ∃ l u : A, ∀ y, p y = p x ↔ l ≤ y ∧ y ≤ u
  joinSD : ∀ x y z, p (x ⊔ y) = p (x ⊔ z) → p (x ⊔ (y ⊓ z)) = p (x ⊔ y)
  meetSD : ∀ x y z, p (x ⊓ y) = p (x ⊓ z) → p (x ⊓ (y ⊔ z)) = p (x ⊓ y)

variable {A B C : Type} [CompleteLattice A] {p : A → B}

theorem Exact.recode (h : Exact p) (q : A → C)
    (same : ∀ a b, q a = q b ↔ p a = p b) : Exact q := by
  constructor
  · intro w x y z wx yz
    exact (same _ _).mpr (h.join ((same _ _).mp wx) ((same _ _).mp yz))
  · intro w x y z wx yz
    exact (same _ _).mpr (h.meet ((same _ _).mp wx) ((same _ _).mp yz))
  · intro x
    obtain ⟨l,u,b⟩ := h.interval x
    exact ⟨l,u,fun y => (same _ _).trans (b y)⟩
  · intro x y z e
    exact (same _ _).mpr (h.joinSD _ _ _ ((same _ _).mp e))
  · intro x y z e
    exact (same _ _).mpr (h.meetSD _ _ _ ((same _ _).mp e))

theorem Exact.realize (h : Exact p) (sur : Function.Surjective p) :
    ∃ (L : CompleteLattice B) (f : @CompleteLatticeHom A B _ L),
      (∀ a, f a = p a) ∧ Function.Surjective f := by
  choose v hv using sur
  choose bot top bounds using fun b => h.interval (v b)
  have cut (b : B) (x : A) : p x = b ↔ bot b ≤ x ∧ x ≤ top b := by
    simpa only [hv] using bounds b x
  have lu (b : B) : bot b ≤ top b := (le_trans ((cut b _).mp (hv b)).1 ((cut b _).mp (hv b)).2)
  have pl (b : B) : p (bot b) = b := (cut _ _).mpr ⟨le_rfl,lu b⟩
  have pu (b : B) : p (top b) = b := (cut _ _).mpr ⟨lu b,le_rfl⟩
  let : PartialOrder B := PartialOrder.lift top (Function.LeftInverse.injective pu)
  have m : Monotone p := by
    intro x y le
    have e : p (top (p x) ⊔ y) = p y :=
      (h.join (pu _) (rfl : p y = p y)).trans (congrArg p (sup_eq_right.mpr le))
    exact le_sup_left.trans ((cut _ _).mp e).2
  have gc : GaloisConnection p top := by
    intro x b
    exact ⟨fun le => ((cut (p x) x).mp rfl).2.trans le,
      fun le => (m le).trans (pu b).le⟩
  have gc' : GaloisConnection bot p := by
    intro b x
    refine ⟨fun le => (pl b).ge.trans (m le), fun le => ?_⟩
    have e : p (top b ⊓ x) = b := by
      have eq := h.meet (rfl : p (top b) = p (top b)) (pu (p x)).symm
      exact eq.trans ((congrArg p (inf_eq_left.mpr (show top b ≤ top (p x) from le))).trans (pu b))
    exact ((cut _ _).mp e).1.trans inf_le_right
  let : CompleteLattice B := (gc.toGaloisInsertion fun b => (pu b).ge).liftCompleteLattice
  exact ⟨inferInstance,
    { toFun := p
      map_sInf' := fun s => by rw [gc'.u_sInf,sInf_image]
      map_sSup' := fun s => by rw [gc.l_sSup,sSup_image] }, fun _ => rfl,fun b => ⟨_,hv b⟩⟩

theorem Exact.with_laws (h : Exact p) (sur : Function.Surjective p) :
    ∃ (L : CompleteLattice B), let _ := L
    ∃ f : CompleteLatticeHom A B, (∀ a, f a = p a) ∧ Function.Surjective f ∧
      (∀ x y z : B, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
      (∀ x y z : B, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y) := by
  obtain ⟨L,f,e,hf⟩ := h.realize sur
  let _ := L
  refine ⟨L,f,e,hf,?_,?_⟩
  · intro x y z
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,rfl⟩ := hf y
    obtain ⟨c,rfl⟩ := hf z
    simp only [← map_sup,← map_inf]
    simpa only [e] using h.joinSD a b c
  · intro x y z
    obtain ⟨a,rfl⟩ := hf x
    obtain ⟨b,rfl⟩ := hf y
    obtain ⟨c,rfl⟩ := hf z
    simp only [← map_inf,← map_sup]
    simpa only [e] using h.meetSD a b c

end Refinement222

namespace Refinement222

/-- Two principal intervals interchanged by a simple reflection.
The only hypothesis about covers is for a cover crossing the cut. -/
structure Wall {A : Type} [Lattice A] (P : A → Prop) (s : A → A) (a b : A) : Prop where
  up : ∀ x, P x ↔ a ≤ x
  down : ∀ x, ¬ P x ↔ x ≤ b
  inv : ∀ x, s (s x) = x
  flip : ∀ x, P (s x) ↔ ¬ P x
  mono : ∀ {x y}, (P x ↔ P y) → x ≤ y → s x ≤ s y
  cross : ∀ {x y}, ¬ P x → P y → x ≤ y → x ≤ s y
  jump : ∀ {x y}, ¬ P x → P y → x ⋖ y → s x = y

variable {A : Type} [Lattice A] {P : A → Prop} {s : A → A} {a b : A}

namespace Wall

theorem cross' (w : Wall P s a b) {x y} (hx : ¬ P x) (hy : P y) (le : x ≤ y) :
    s x ≤ y := by
  have t := w.mono (show P x ↔ P (s y) by rw [w.flip]; simp [hx,hy]) (w.cross hx hy le)
  rwa [w.inv] at t

theorem dual (w : Wall P s a b) : Wall (A := Aᵒᵈ) (fun x => ¬P x) s b a := by
  constructor
  · exact w.down
  · intro x
    exact not_not.trans (w.up _)
  · exact w.inv
  · intro x
    exact not_congr (w.flip _)
  · intro x y he le
    exact w.mono (not_iff_not.mp he.symm) le
  · intro x y hx hy le
    exact w.cross' hy (not_not.mp hx) le
  · intro x y hx hy cov
    have e := w.jump hy (not_not.mp hx) (show @CovBy A _ y x from
      ⟨cov.1,fun {_} h g => cov.2 g h⟩)
    exact (congrArg s e).symm.trans (w.inv _)

theorem join_bit (w : Wall P s a b) (x y : A) : P (x ⊔ y) ↔ P x ∨ P y := by
  apply not_iff_not.mp
  rw [not_or,w.down,w.down,w.down,sup_le_iff]

theorem meet_bit (w : Wall P s a b) (x y : A) : P (x ⊓ y) ↔ P x ∧ P y := by
  rw [w.up,w.up,w.up,le_inf_iff]

theorem same_join (w : Wall P s a b) {x y} (h : P x ↔ P y) :
    s (x ⊔ y) = s x ⊔ s y := by
  have ex : P (x ⊔ y) ↔ P x := by rw [w.join_bit,← h,or_self]
  have ey := ex.trans h
  have dualbit : P (s (s x ⊔ s y)) ↔ P x := by
    rw [w.flip,w.join_bit,w.flip,w.flip,← h,or_self,not_not]
  refine le_antisymm ?_ (sup_le (w.mono ex.symm le_sup_left) (w.mono ey.symm le_sup_right))
  have sub : x ⊔ y ≤ s (s x ⊔ s y) := by
    have p : P (s x) ↔ P (s x ⊔ s y) := by rw [w.join_bit,w.flip,w.flip,← h,or_self]
    have q : P (s y) ↔ P (s x ⊔ s y) := by rw [w.join_bit,w.flip,w.flip,← h,or_self]
    exact sup_le (by simpa only [w.inv] using w.mono p le_sup_left)
      (by simpa only [w.inv] using w.mono q le_sup_right)
  simpa only [w.inv] using w.mono (ex.trans dualbit.symm) sub

theorem same_meet (w : Wall P s a b) {x y} (h : P x ↔ P y) :
    s (x ⊓ y) = s x ⊓ s y :=
  w.dual.same_join (x:=x) (y:=y) (not_congr h)

theorem jump_join (w : Wall P s a b) {y} (hy : ¬ P y) :
    s (a ⊔ y) = b ⊓ (a ⊔ y) := by
  let v := a ⊔ y
  have hv : P v := (w.up _).mpr le_sup_left
  have hn : ¬ P (b ⊓ v) := (w.down _).mpr inf_le_left
  have c : b ⊓ v ⋖ v := by
    refine ⟨lt_of_le_of_ne inf_le_right (fun e => hn (e.symm ▸ hv)),?_⟩
    intro z l g
    by_cases hz : P z
    · have yz : y ≤ z := (le_inf ((w.down _).mp hy) (show y ≤ v from le_sup_right)).trans l.le
      exact g.not_ge (sup_le ((w.up _).mp hz) yz)
    · exact l.not_ge (le_inf ((w.down _).mp hz) g.le)
  exact (congrArg s (w.jump hn hv c)).symm.trans (w.inv _)

theorem mixed_join (w : Wall P s a b) {x y} (hx : P x) (hy : ¬ P y) :
    s (x ⊔ y) = s x ⊔ (b ⊓ (a ⊔ y)) := by
  have p := w.same_join (x:=x) (y:=a ⊔ y)
    (iff_of_true hx ((w.up _).mpr le_sup_left))
  rwa [w.jump_join hy,← sup_assoc,sup_eq_left.mpr ((w.up _).mp hx)] at p

theorem mixed_join' (w : Wall P s a b) {x y} (hx : P x) (hy : ¬ P y) :
    s (x ⊔ y) = s x ⊔ (b ⊓ (x ⊔ y)) := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rw [w.mixed_join hx hy]
    exact sup_le_sup_left (inf_le_inf_left b
      (sup_le_sup_right ((w.up _).mp hx) y)) (s x)
  · exact w.mono (by rw [w.join_bit]; simp [hx]) le_sup_left
  · exact w.cross ((w.down _).mpr inf_le_left)
      ((w.join_bit _ _).mpr (Or.inl hx)) inf_le_right

end Wall
end Refinement222

namespace Refinement222

variable {A B : Type} [Lattice A] {P : A → Prop} {s : A → A} {a b : A} {f : A → B}

theorem Exact.dual (h : Exact f) : Exact (A := Aᵒᵈ) (B := B) f := by
  refine ⟨h.meet,h.join,?_,h.meetSD,h.joinSD⟩
  intro x
  obtain ⟨l,u,bds⟩ := h.interval x
  exact ⟨u,l,fun y => (bds _).trans and_comm⟩

namespace Wall

theorem reflected_join (w : Wall P s a b) (h : Exact f)
    {x y x' y' : A} (xx : P x ↔ P x') (yy : P y ↔ P y')
    (fx : f x = f x') (fy : f y = f y')
    (sx : f (s x) = f (s x')) (sy : f (s y) = f (s y')) :
    f (s (x ⊔ y)) = f (s (x' ⊔ y')) := by
  by_cases hx : P x <;> by_cases hy : P y
  · rw [w.same_join (iff_of_true hx hy),
        w.same_join (iff_of_true (xx.mp hx) (yy.mp hy))]
    exact h.join sx sy
  · rw [w.mixed_join hx hy,w.mixed_join (xx.mp hx) (mt yy.mpr hy)]
    exact h.join sx (h.meet rfl (h.join rfl fy))
  · rw [sup_comm x y,sup_comm x' y',w.mixed_join hy hx,
        w.mixed_join (yy.mp hy) (mt xx.mpr hx)]
    exact h.join sy (h.meet rfl (h.join rfl fx))
  · rw [w.same_join (iff_of_false hx hy),
        w.same_join (iff_of_false (mt xx.mpr hx) (mt yy.mpr hy))]
    exact h.join sx sy

/-- This second mixed formula compares just the two outputs. The
additional reflected coordinate in the hypothesis is used only when
the other two inputs belong to the same half. -/
theorem reflected_joinSD (w : Wall P s a b) (h : Exact f) (x y z : A)
    (side : P (x ⊔ y) ↔ P (x ⊔ z)) (eq : f (x ⊔ y) = f (x ⊔ z))
    (se : f (s (x ⊔ y)) = f (s (x ⊔ z))) :
    f (s (x ⊔ (y ⊓ z))) = f (s (x ⊔ y)) := by
  have same (t : P y ↔ P z) (u : P x ↔ P y) :
      f (s (x ⊔ (y ⊓ z))) = f (s (x ⊔ y)) := by
    have e : P x ↔ P (y ⊓ z) := by rw [w.meet_bit,← t,and_self]; exact u
    rw [w.same_join e,w.same_meet t,w.same_join u]
    rw [w.same_join u,w.same_join (u.trans t)] at se
    exact h.joinSD _ _ _ se
  have base := h.joinSD x y z eq
  by_cases hx : P x
  · by_cases hy : P y
    · by_cases hz : P z
      · exact same (iff_of_true hy hz) (iff_of_true hx hy)
      · have ht : ¬P (y ⊓ z) := fun c => hz ((w.meet_bit _ _).mp c).2
        apply Eq.trans _ se.symm
        rw [w.mixed_join' hx ht,w.mixed_join' hx hz]
        exact h.join rfl (h.meet rfl (base.trans eq))
    · have ht : ¬P (y ⊓ z) := fun c => hy ((w.meet_bit _ _).mp c).1
      rw [w.mixed_join' hx ht,w.mixed_join' hx hy]
      exact h.join rfl (h.meet rfl base)
  · have t : P y ↔ P z := by simpa only [w.join_bit,hx,false_or] using side
    by_cases hy : P y
    · have hz := t.mp hy
      have ht := (w.meet_bit _ _).mpr ⟨hy,hz⟩
      rw [sup_comm x y,sup_comm x z,w.mixed_join hy hx,w.mixed_join hz hx] at se
      rw [sup_comm x _,sup_comm x y,w.mixed_join ht hx,w.mixed_join hy hx,w.same_meet t]
      rw [sup_comm (s y),sup_comm (s z)] at se
      rw [sup_comm (s y ⊓ s z),sup_comm (s y)]
      exact h.joinSD _ _ _ se
    · exact same t (iff_of_false hx hy)

end Wall
end Refinement222

namespace Refinement222

variable {A B : Type} [Lattice A] {P : A → Prop} {s : A → A} {a b : A} {f : A → B}

namespace Wall

theorem clip (w : Wall P s a b) (h : Exact f) (x : A) :
    ∃ l u : A, (P l ↔ P x) ∧ (P u ↔ P x) ∧
      ∀ y : A, ((P y ↔ P x) ∧ f y = f x) ↔ l ≤ y ∧ y ≤ u := by
  obtain ⟨l,u,bds⟩ := h.interval x
  obtain ⟨lx,xu⟩ := (bds x).mp rfl
  by_cases hx : P x
  · refine ⟨a ⊔ l,u,iff_of_true ((w.up _).mpr le_sup_left) hx,
      iff_of_true ((w.up _).mpr (((w.up _).mp hx).trans xu)) hx,?_⟩
    intro y
    rw [bds,sup_le_iff,← w.up]
    tauto
  · refine ⟨l,b ⊓ u,iff_of_false ((w.down _).mpr (lx.trans ((w.down _).mp hx))) hx,
      iff_of_false ((w.down _).mpr inf_le_left) hx,?_⟩
    intro y
    rw [bds,le_inf_iff,← w.down]
    tauto

theorem refine_interval (w : Wall P s a b) (h : Exact f) (x : A) :
    ∃ l u : A, ∀ y : A, ((P y ↔ P x) ∧ f y = f x ∧ f (s y) = f (s x)) ↔ l ≤ y ∧ y ≤ u := by
  obtain ⟨l,u,_,_,one⟩ := w.clip h x
  obtain ⟨r,t,hr,ht,two⟩ := w.clip h (s x)
  refine ⟨l ⊔ s r,u ⊓ s t,?_⟩
  intro y
  rw [sup_le_iff,le_inf_iff]
  constructor
  · rintro ⟨side,e,g⟩
    have d : P (s y) ↔ P (s x) := by rw [w.flip,w.flip]; exact not_congr side
    obtain ⟨ly,yu⟩ := (one y).mp ⟨side,e⟩
    obtain ⟨ry,yt⟩ := (two (s y)).mp ⟨d,g⟩
    exact ⟨⟨ly,by simpa only [w.inv] using w.mono (hr.trans d.symm) ry⟩,
      yu,by simpa only [w.inv] using w.mono (d.trans ht.symm) yt⟩
  · rintro ⟨⟨ly,ry⟩,yu,yt⟩
    obtain ⟨side,e⟩ := (one y).mpr ⟨ly,yu⟩
    have a1 : P (s r) ↔ P x := by rw [w.flip,hr,w.flip,not_not]
    have a2 : P (s t) ↔ P x := by rw [w.flip,ht,w.flip,not_not]
    have g := (two (s y)).mpr ⟨by simpa only [w.inv] using w.mono (a1.trans side.symm) ry,
      by simpa only [w.inv] using w.mono (side.trans a2.symm) yt⟩
    exact ⟨side,e,g.2⟩

def observe (P : A → Prop) (s : A → A) (f : A → B) (x : A) : Prop × B × B :=
  (P x,f x,f (s x))

omit [Lattice A] in
theorem same_observe {x y : A} : observe P s f x = observe P s f y ↔
    (P x ↔ P y) ∧ f x = f y ∧ f (s x) = f (s y) := by simp [observe]

/-- Reflection refinement of a semidistributive observation. -/
theorem refine_exact (w : Wall P s a b) (h : Exact f) : Exact (observe P s f) := by
  constructor
  · intro x x' y y' e t
    obtain ⟨xx,fx,sx⟩ := same_observe.mp e
    obtain ⟨yy,fy,sy⟩ := same_observe.mp t
    exact same_observe.mpr ⟨by rw [w.join_bit,w.join_bit,xx,yy], h.join fx fy,
      w.reflected_join h xx yy fx fy sx sy⟩
  · intro x x' y y' e t
    obtain ⟨xx,fx,sx⟩ := same_observe.mp e
    obtain ⟨yy,fy,sy⟩ := same_observe.mp t
    exact same_observe.mpr ⟨by rw [w.meet_bit,w.meet_bit,xx,yy],h.meet fx fy,
      w.dual.reflected_join h.dual (not_congr xx) (not_congr yy) fx fy sx sy⟩
  · intro x
    obtain ⟨l,u,g⟩ := w.refine_interval h x
    exact ⟨l,u,fun y => same_observe.trans (g y)⟩
  · intro x y z e
    obtain ⟨side,eq,se⟩ := same_observe.mp e
    refine same_observe.mpr ⟨?_,h.joinSD x y z eq,w.reflected_joinSD h x y z side eq se⟩
    rw [w.join_bit,w.join_bit] at side
    rw [w.join_bit,w.join_bit,w.meet_bit]
    tauto
  · intro x y z e
    obtain ⟨side,eq,se⟩ := same_observe.mp e
    refine same_observe.mpr ⟨?_,h.meetSD x y z eq,
      w.dual.reflected_joinSD h.dual x y z (not_congr side) eq se⟩
    rw [w.meet_bit,w.meet_bit] at side
    rw [w.meet_bit,w.meet_bit,w.join_bit]
    tauto

end Wall
end Refinement222

namespace Projection222

variable {A : Type*} [CompleteLattice A]

/-- Joint order reflection needs only separating strictly comparable elements.
The separating quotients for the two laws can depend on the pair. -/
theorem semidistributive_of_strict (T : ℕ → Type)
    (sep : ∀ a b : A, a < b → ∃ (k : ℕ) (F : CompleteLattice (T k)),
      let _ := F
      ∃ f : CompleteLatticeHom A (T k), Function.Surjective f ∧ f a ≠ f b ∧
        (∀ x y z : T k, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
        (∀ x y z : T k, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)) :
    ((∀ x y z : A, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
     (∀ x y z : A, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)) ∧
    (∀ x y : A, x ≠ y →
      ∃ (k : ℕ) (F : CompleteLattice (T k)), let _ := F
      ∃ f : CompleteLatticeHom A (T k), Function.Surjective f ∧ f x ≠ f y) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro x y z eq
    by_contra bad
    have lt : x ⊔ (y ⊓ z) < x ⊔ y := lt_of_le_of_ne (sup_le_sup_left inf_le_left x) bad
    obtain ⟨k,F,f,_,ne,sd,_⟩ := sep _ _ lt
    let _ := F
    apply ne
    rw [map_sup,map_inf,map_sup]
    exact sd _ _ _ (by simpa only [map_sup] using congrArg f eq)
  · intro x y z eq
    by_contra bad
    have lt : x ⊓ y < x ⊓ (y ⊔ z) :=
      lt_of_le_of_ne (inf_le_inf_left x le_sup_left) (Ne.symm bad)
    obtain ⟨k,F,f,_,ne,_,sd⟩ := sep _ _ lt
    let _ := F
    apply ne
    rw [map_inf,map_inf,map_sup]
    exact (sd _ _ _ (by simpa only [map_inf] using congrArg f eq)).symm
  · intro x y ne
    by_cases h : x ≤ y
    · obtain ⟨k,F,f,hf,d,_⟩ := sep x y (lt_of_le_of_ne h ne)
      exact ⟨k,F,f,hf,d⟩
    · have lt : x ⊓ y < x := lt_of_le_of_ne inf_le_left fun e =>
        h (e ▸ (inf_le_right : x ⊓ y ≤ y))
      obtain ⟨k,F,f,hf,d,_⟩ := sep _ _ lt
      let _ := F
      refine ⟨k,F,f,hf,fun e => d ?_⟩
      rw [map_inf,e,inf_idem]

end Projection222

namespace Refinement222

variable {A B I : Type} [CompleteLattice A] {f : A → B}

/-- Recode the realized finite alphabet by Fin k. -/
theorem Exact.separate [Finite B] (h : Exact f) {x y : A} (ne : f x ≠ f y) :
    ∃ (k : ℕ) (F : CompleteLattice (Fin k)), let _ := F
      ∃ q : CompleteLatticeHom A (Fin k), Function.Surjective q ∧ q x ≠ q y ∧
        (∀ x y z : Fin k, F.sup x y = F.sup x z → F.sup x (F.inf y z) = F.sup x y) ∧
        (∀ x y z : Fin k, F.inf x y = F.inf x z → F.inf x (F.sup y z) = F.inf x y) := by
  let e := Finite.equivFin (Set.range f)
  let p : A → Fin (Nat.card (Set.range f)) := e ∘ Set.rangeFactorization f
  have s : Function.Surjective p := e.surjective.comp Set.rangeFactorization_surjective
  have same (a b : A) : p a = p b ↔ f a = f b :=
    e.injective.eq_iff.trans Subtype.ext_iff
  obtain ⟨L,q,g,sq,sd⟩ := (h.recode p same).with_laws s
  exact ⟨_,L,q,sq,fun t => ne ((same _ _).mp ((g x).symm.trans (t.trans (g y)))),sd⟩

theorem unit_exact : Exact (fun _ : A => ()) := by
  exact ⟨fun _ _ => rfl,fun _ _ => rfl,fun _ => ⟨⊥,⊤,fun y =>
    ⟨fun _ => ⟨bot_le,le_top⟩,fun _ => rfl⟩⟩,fun _ _ _ _ => rfl,fun _ _ _ _ => rfl⟩

/-- A word of wall involutions admits a common finite observation that
recovers a chosen final side. It also recovers the intermediate sides. -/
theorem word_observation (P : I → A → Prop) (s : I → A → A)
    (a b : I → A) (walls : ∀ i, Wall (P i) (s i) (a i) (b i))
    (i : I) (w : List I) :
    ∃ (D : Type) (_ : Finite D) (p : A → D), Exact p ∧
      ∀ x y, p x = p y →
        (P i (w.foldl (fun u j => s j u) x) ↔ P i (w.foldl (fun u j => s j u) y)) := by
  induction w with
  | nil =>
    refine ⟨_,inferInstance,_,(walls i).refine_exact unit_exact,?_⟩
    exact fun _ _ e => (Wall.same_observe.mp e).1
  | cons j w ih =>
    obtain ⟨D,fin,p,h,r⟩ := ih
    refine ⟨_,inferInstance,_,(walls j).refine_exact h,?_⟩
    exact fun _ _ e => r _ _ (Wall.same_observe.mp e).2.2

/-- A separating family of transported side tests suffices.
No continuity of binary operations or compactness is assumed. -/
theorem wall_criterion (P : I → A → Prop) (s : I → A → A)
    (a b : I → A) (walls : ∀ i, Wall (P i) (s i) (a i) (b i))
    (reach : ∀ x y : A, x < y → ∃ (i : I) (w : List I),
      ¬ (P i (w.foldl (fun u j => s j u) x) ↔ P i (w.foldl (fun u j => s j u) y))) :
    ((∀ x y z : A, x ⊔ y = x ⊔ z → x ⊔ (y ⊓ z) = x ⊔ y) ∧
     (∀ x y z : A, x ⊓ y = x ⊓ z → x ⊓ (y ⊔ z) = x ⊓ y)) ∧
    (∀ x y : A, x ≠ y →
      ∃ (k : ℕ) (F : CompleteLattice (Fin k)), let _ := F
      ∃ f : CompleteLatticeHom A (Fin k), Function.Surjective f ∧ f x ≠ f y) := by
  apply Projection222.semidistributive_of_strict Fin
  intro x y le
  obtain ⟨i,w,no⟩ := reach x y le
  obtain ⟨D,fin,p,h,r⟩ := word_observation P s a b walls i w
  exact h.separate (fun e => no (r x y e))

end Refinement222

noncomputable section

namespace Geometry223

open CoxeterSystem Finset OMA.S_arxiv_2502_05875

section TitsRep

variable {B : Type*} [Fintype B] [DecidableEq B]

omit [Fintype B] in
private def cEntry (M : CoxeterMatrix B) (i j : B) : ℝ :=
  if i = j then 1
  else if M i j = 0 then -1
  else -Real.cos (Real.pi / (M i j : ℝ))

omit [Fintype B] in
private lemma cEntry_self (M : CoxeterMatrix B) (i : B) : cEntry M i i = 1 := by
  simp [cEntry]

omit [Fintype B] in
private lemma cEntry_symm (M : CoxeterMatrix B) (i j : B) : cEntry M i j = cEntry M j i := by
  unfold cEntry
  by_cases h : i = j
  · subst h; simp
  · have h' : j ≠ i := Ne.symm h
    simp [h, h', M.symmetric i j]

omit [Fintype B] in
private lemma cEntry_nonpos_of_ne (M : CoxeterMatrix B) {i j : B} (h : i ≠ j) :
    cEntry M i j ≤ 0 := by
  unfold cEntry
  rw [if_neg h]
  by_cases h0 : M i j = 0
  · rw [if_pos h0]; norm_num
  · rw [if_neg h0]
    have h2 : 2 ≤ M i j := by
      have h1 : M i j ≠ 1 := M.off_diagonal i j h
      omega
    have hle : Real.pi / (M i j : ℝ) ≤ Real.pi / 2 := by
      apply div_le_div_of_nonneg_left Real.pi_pos.le (by positivity)
      exact_mod_cast h2
    have hcos : 0 ≤ Real.cos (Real.pi / (M i j : ℝ)) :=
      Real.cos_nonneg_of_mem_Icc
        ⟨by linarith [Real.pi_pos, div_nonneg Real.pi_pos.le (Nat.cast_nonneg (M i j))], hle⟩
    linarith

private def bilin (M : CoxeterMatrix B) (i : B) (v : B → ℝ) : ℝ :=
  ∑ j : B, cEntry M i j * v j

private lemma bilin_add (M : CoxeterMatrix B) (i : B) (v w : B → ℝ) :
    bilin M i (v + w) = bilin M i v + bilin M i w := by
  simp [bilin, mul_add, Finset.sum_add_distrib]

private lemma bilin_smul (M : CoxeterMatrix B) (i : B) (a : ℝ) (v : B → ℝ) :
    bilin M i (a • v) = a * bilin M i v := by
  simp only [bilin, Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

private lemma bilin_single (M : CoxeterMatrix B) (i j : B) :
    bilin M i (Pi.single j (1 : ℝ)) = cEntry M i j := by
  simp [bilin, Pi.single_apply]

private def sRefl (M : CoxeterMatrix B) (i : B) : Module.End ℝ (B → ℝ) where
  toFun v := v - (2 * bilin M i v) • Pi.single i (1 : ℝ)
  map_add' v w := by
    ext k
    simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, bilin_add]
    ring
  map_smul' a v := by
    ext k
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, bilin_smul]
    ring

private lemma sRefl_apply (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    sRefl M i v = v - (2 * bilin M i v) • Pi.single i (1 : ℝ) := rfl

private lemma bilin_sRefl (M : CoxeterMatrix B) (i j : B) (v : B → ℝ) :
    bilin M j (sRefl M i v) = bilin M j v - 2 * cEntry M j i * bilin M i v := by
  have hsub : bilin M j (v - (2 * bilin M i v) • Pi.single i (1 : ℝ)) =
      bilin M j v - bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
    rw [sub_eq_add_neg, bilin_add]
    have hneg : bilin M j (-((2 * bilin M i v) • Pi.single i (1 : ℝ))) =
        -bilin M j ((2 * bilin M i v) • Pi.single i (1 : ℝ)) := by
      have := bilin_smul M j (-1) ((2 * bilin M i v) • Pi.single i (1 : ℝ))
      simpa using this
    rw [hneg, sub_eq_add_neg]
  rw [sRefl_apply, hsub, bilin_smul, bilin_single]
  ring

private lemma bilin_sRefl_self (M : CoxeterMatrix B) (i : B) (v : B → ℝ) :
    bilin M i (sRefl M i v) = -bilin M i v := by
  rw [bilin_sRefl, cEntry_self]
  ring

private lemma sRefl_mul_self (M : CoxeterMatrix B) (i : B) :
    sRefl M i * sRefl M i = 1 := by
  apply LinearMap.ext; intro v; ext k
  change sRefl M i (sRefl M i v) k = v k
  rw [sRefl_apply, bilin_sRefl_self, sRefl_apply]
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

private def chebS (θ : ℝ) (r : ℤ) : ℝ :=
  Real.sin ((r : ℝ) * θ) / Real.sin θ

private lemma chebS_rec (θ : ℝ) (hsin : Real.sin θ ≠ 0) (r : ℤ) :
    chebS θ (r + 1) + chebS θ (r - 1) = 2 * Real.cos θ * chebS θ r := by
  unfold chebS
  field_simp [hsin]
  have h1 : ((r + 1 : ℤ) : ℝ) * θ = (r : ℝ) * θ + θ := by push_cast; ring
  have h2 : θ * ((r - 1 : ℤ) : ℝ) = (r : ℝ) * θ - θ := by push_cast; ring
  have h3 : θ * (r : ℝ) = (r : ℝ) * θ := by ring
  rw [h1, h2, h3, Real.sin_add, Real.sin_sub]
  ring

private lemma chebS_zero (θ : ℝ) : chebS θ 0 = 0 := by simp [chebS]

private lemma chebS_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ 1 = 1 := by
  simp [chebS, hsin]

private lemma chebS_neg_one (θ : ℝ) (hsin : Real.sin θ ≠ 0) : chebS θ (-1) = -1 := by
  simp [chebS, hsin]

omit [Fintype B] [DecidableEq B] in
private lemma coxeter_two_le (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j) (hm : M i j ≠ 0) :
    2 ≤ M i j := by
  have h1 : M i j ≠ 1 := M.off_diagonal i j hij
  omega

private lemma bilin_pow_sRefl_mul (M : CoxeterMatrix B) {i j : B} (hij : i ≠ j)
    (hm : M i j ≠ 0) (v : B → ℝ) (k : ℕ) :
    let θ := Real.pi / (M i j : ℝ)
    bilin M i (((sRefl M i * sRefl M j) ^ k) v) =
      -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v ∧
    bilin M j (((sRefl M i * sRefl M j) ^ k) v) =
      chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v := by
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := by
    have hm1 : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
    exact div_lt_self Real.pi_pos hm1
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  have hc_ji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hc_ij]
  induction k with
  | zero =>
    simp [chebS_neg_one θ hsin, chebS_zero, chebS_one θ hsin]
  | succ k ih =>
    rcases ih with ⟨ih1, ih2⟩
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    dsimp only
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have hb1 : bilin M i (sRefl M i (sRefl M j w)) =
        -(bilin M i w + 2 * Real.cos θ * bilin M j w) := by
      rw [bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hb2 : bilin M j (sRefl M i (sRefl M j w)) =
        2 * Real.cos θ * bilin M i w + (4 * (Real.cos θ) ^ 2 - 1) * bilin M j w := by
      rw [bilin_sRefl, hc_ji, bilin_sRefl_self, bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have hr3 := chebS_rec θ hsin (2 * (k : ℤ) + 2)
    have hz1 : (2 * ((k + 1 : ℕ) : ℤ) - 1) = 2 * (k : ℤ) + 1 := by push_cast; ring
    have hz2 : (2 * ((k + 1 : ℕ) : ℤ)) = 2 * (k : ℤ) + 2 := by push_cast; ring
    have hz3 : (2 * (k : ℤ) + 2 + 1) = 2 * (k : ℤ) + 3 := by ring
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    have he3 : 2 * (k : ℤ) + 2 + 1 = 2 * (k : ℤ) + 3 := by ring
    have he4 : 2 * (k : ℤ) + 2 - 1 = 2 * (k : ℤ) + 1 := by ring
    rw [he1, he2] at hr2
    rw [he3, he4] at hr3
    rw [hz1, hz2, hz3]
    constructor
    · rw [hb1, ih1, ih2]
      linear_combination (bilin M i v) * hr1 + (bilin M j v) * hr2
    · rw [hb2, ih1, ih2]
      linear_combination -(2 * Real.cos θ * bilin M i v) * hr1 -
        (2 * Real.cos θ * bilin M j v) * hr2 - (bilin M i v) * hr2 - (bilin M j v) * hr3

private lemma sRefl_mul_pow_eq_one (M : CoxeterMatrix B) (i j : B) :
    (sRefl M i * sRefl M j) ^ (M i j) = 1 := by
  by_cases hij : i = j
  · subst hij
    rw [M.diagonal i, pow_one, sRefl_mul_self]
  by_cases hm : M i j = 0
  · rw [hm, pow_zero]
  have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
  set m := M i j
  set θ := Real.pi / (m : ℝ)
  have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
  have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
  have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
  have hc_ij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
  apply LinearMap.ext; intro v; ext t
  change ((sRefl M i * sRefl M j) ^ m) v t = v t
  have hstep : ∀ k : ℕ, ((sRefl M i * sRefl M j) ^ (k + 1)) v t -
      ((sRefl M i * sRefl M j) ^ k) v t =
      -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
        (if t = i then 1 else 0) -
      2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
        (if t = j then 1 else 0) := by
    intro k
    have hpow : ((sRefl M i * sRefl M j) ^ (k + 1)) v =
        sRefl M i (sRefl M j (((sRefl M i * sRefl M j) ^ k) v)) := by
      rw [pow_succ', Module.End.mul_apply, Module.End.mul_apply]
    rw [hpow]
    set w := ((sRefl M i * sRefl M j) ^ k) v
    have h1 : bilin M i w =
        -chebS θ (2 * (k : ℤ) - 1) * bilin M i v - chebS θ (2 * (k : ℤ)) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).1
    have h2 : bilin M j w =
        chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v :=
      (bilin_pow_sRefl_mul M hij hm v k).2
    have hbi : bilin M i (sRefl M j w) = bilin M i w + 2 * Real.cos θ * bilin M j w := by
      rw [bilin_sRefl, hc_ij]; ring
    have hr1 := chebS_rec θ hsin (2 * (k : ℤ))
    have hr2 := chebS_rec θ hsin (2 * (k : ℤ) + 1)
    have he1 : 2 * (k : ℤ) + 1 + 1 = 2 * (k : ℤ) + 2 := by ring
    have he2 : 2 * (k : ℤ) + 1 - 1 = 2 * (k : ℤ) := by ring
    rw [he1, he2] at hr2
    have hbi' : bilin M i (sRefl M j w) =
        chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v := by
      rw [hbi, h1, h2]
      linear_combination -(bilin M i v) * hr1 - (bilin M j v) * hr2
    rw [sRefl_apply, hbi', sRefl_apply]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    rw [h2]
    ring
  have hteles : ((sRefl M i * sRefl M j) ^ m) v t - v t =
      ∑ k ∈ Finset.range m,
        (((sRefl M i * sRefl M j) ^ (k + 1)) v t - ((sRefl M i * sRefl M j) ^ k) v t) := by
    rw [Finset.sum_range_sub (fun k => ((sRefl M i * sRefl M j) ^ k) v t)]
    simp
  have hsum_cheb : ∀ a : ℤ, ∑ k ∈ Finset.range m, chebS θ (2 * (k : ℤ) + a) = 0 := by
    intro a
    have hterm : ∀ k : ℕ, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) =
        Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
        Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
      intro k
      have hL : (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) = ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ - θ := by
        push_cast; ring
      have hR : (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
          ((2 * (k : ℤ) + a : ℤ) : ℝ) * θ + θ := by
        push_cast; ring
      rw [hL, hR, Real.cos_sub, Real.cos_add]
      ring
    have hmul : 2 * Real.sin θ * (∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)) = 0 := by
      rw [Finset.mul_sum]
      calc ∑ k ∈ Finset.range m, 2 * Real.sin θ * Real.sin ((2 * (k : ℤ) + a : ℤ) * θ)
        _ = ∑ k ∈ Finset.range m, (Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ) -
              Real.cos (((2 * ((k + 1 : ℕ) : ℤ) + a - 1 : ℤ) : ℝ) * θ)) :=
            Finset.sum_congr rfl fun k _ => hterm k
        _ = Real.cos (((a - 1 : ℤ) : ℝ) * θ) -
            Real.cos (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) := by
            rw [Finset.sum_range_sub' (fun k => Real.cos (((2 * (k : ℤ) + a - 1 : ℤ) : ℝ) * θ))]
            simp
        _ = 0 := by
            have h2m : (((2 * (m : ℤ) + a - 1 : ℤ) : ℝ) * θ) =
                (((a - 1 : ℤ) : ℝ) * θ) + 2 * Real.pi := by
              have hm0 : (m : ℝ) ≠ 0 := by positivity
              simp only [θ]; push_cast; field_simp [hm0]; ring
            rw [h2m, Real.cos_add_two_pi, sub_self]
    have h2s : 2 * Real.sin θ ≠ 0 := mul_ne_zero two_ne_zero hsin
    have hsum0 : ∑ k ∈ Finset.range m, Real.sin ((2 * (k : ℤ) + a : ℤ) * θ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left h2s
    simp only [chebS, ← Finset.sum_div, hsum0, zero_div]
  have hdiff : ((sRefl M i * sRefl M j) ^ m) v t - v t = 0 := by
    rw [hteles]
    simp_rw [hstep]
    rw [Finset.sum_sub_distrib]
    have hA : ∑ k ∈ Finset.range m,
        -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v + chebS θ (2 * (k : ℤ) + 2) * bilin M j v) *
          (if t = i then (1 : ℝ) else 0) = 0 := by
      have : ∀ k, -2 * (chebS θ (2 * (k : ℤ) + 1) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 2) * bilin M j v) * (if t = i then (1 : ℝ) else 0) =
          (-2 * bilin M i v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) +
          (-2 * bilin M j v * (if t = i then 1 else 0)) * chebS θ (2 * (k : ℤ) + 2) := fun k => by ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 1, hsum_cheb 2]
      ring
    have hB : ∑ k ∈ Finset.range m,
        2 * (chebS θ (2 * (k : ℤ)) * bilin M i v + chebS θ (2 * (k : ℤ) + 1) * bilin M j v) *
          (if t = j then (1 : ℝ) else 0) = 0 := by
      have : ∀ k : ℕ, 2 * (chebS θ (2 * (k : ℤ)) * bilin M i v +
          chebS θ (2 * (k : ℤ) + 1) * bilin M j v) * (if t = j then (1 : ℝ) else 0) =
          (2 * bilin M i v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 0) +
          (2 * bilin M j v * (if t = j then 1 else 0)) * chebS θ (2 * (k : ℤ) + 1) := fun k => by
        simp only [add_zero]; split_ifs <;> ring
      simp_rw [this, Finset.sum_add_distrib, ← Finset.mul_sum, hsum_cheb 0, hsum_cheb 1]
      ring
    rw [hA, hB, sub_zero]
  linarith

private def titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) : W →* Module.End ℝ (B → ℝ) :=
  cs.lift ⟨sRefl M, fun i j => sRefl_mul_pow_eq_one M i j⟩

private lemma titsRep_simple {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (i : B) :
    titsRep cs (cs.simple i) = sRefl M i :=
  cs.lift_apply_simple _ i

omit [Fintype B] [DecidableEq B] in
private def IsPosVec (v : B → ℝ) : Prop :=
  (∀ k : B, 0 ≤ v k) ∧ v ≠ 0

omit [Fintype B] in
private lemma isPosVec_single (i : B) : IsPosVec (Pi.single i (1 : ℝ)) := by
  refine ⟨fun k => ?_, ?_⟩
  · by_cases h : k = i <;> simp [h]
  · intro h0
    have := congrFun h0 i
    simp at this

omit [Fintype B] [DecidableEq B] in
private lemma isPosVec_add_smul {u v : B → ℝ} (hu : IsPosVec u) (hv : IsPosVec v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : 0 < a ∨ 0 < b) :
    IsPosVec (a • u + b • v) := by
  refine ⟨fun k => add_nonneg (mul_nonneg ha (hu.1 k)) (mul_nonneg hb (hv.1 k)), ?_⟩
  intro h0
  rcases hab with ha' | hb'
  · apply hu.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg (le_of_lt ha') (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg hb (hv.1 k)
    have h3 : a * u k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt ha')
  · apply hv.2; ext k
    have hk := congrFun h0 k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hk
    have h1 : 0 ≤ a * u k := mul_nonneg ha (hu.1 k)
    have h2 : 0 ≤ b * v k := mul_nonneg (le_of_lt hb') (hv.1 k)
    have h3 : b * v k = 0 := by linarith
    exact (mul_eq_zero.mp h3).resolve_left (ne_of_gt hb')

private lemma titsRep_alternatingWord_pos {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) {k : ℕ}
    (hk : M i j = 0 ∨ k < M i j) :
    ∃ a b : ℝ, 0 ≤ a ∧ 0 ≤ b ∧ (0 < a ∨ 0 < b) ∧
      titsRep cs (cs.wordProd (alternatingWord i j k)) (Pi.single i 1) =
        a • Pi.single i (1 : ℝ) + b • Pi.single j (1 : ℝ) := by
  classical
  by_cases hm : M i j = 0
  · have hcij : cEntry M i j = -1 := by simp [cEntry, hij, hm]
    have hcji : cEntry M j i = -1 := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then ((r + 1 : ℕ) : ℝ) • Pi.single i 1 + (r : ℝ) • Pi.single j 1
           else (r : ℝ) • Pi.single i 1 + ((r + 1 : ℕ) : ℝ) • Pi.single j 1) by
      rw [hrec k]
      by_cases he : Even k
      · refine ⟨(k + 1 : ℕ), k, by positivity, by positivity, Or.inl (by positivity), ?_⟩
        simp [he]
      · refine ⟨k, (k + 1 : ℕ), by positivity, by positivity, Or.inr (by positivity), ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]
        · simp [htj, Ne.symm hij]; ring
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; ring
        · simp [htj, Ne.symm hij]
        · simp [hti, htj]
  · have hkm : k < M i j := hk.resolve_left hm
    have hm2 : 2 ≤ M i j := coxeter_two_le M hij hm
    set m := M i j
    set θ := Real.pi / (m : ℝ)
    have hθ_pos : 0 < θ := div_pos Real.pi_pos (by positivity)
    have hθ_lt : θ < Real.pi := div_lt_self Real.pi_pos (by exact_mod_cast (by omega : 1 < m))
    have hsin : Real.sin θ ≠ 0 := ne_of_gt (Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt)
    have hcij : cEntry M i j = -Real.cos θ := by simp [cEntry, hij, hm, θ, m]
    have hcji : cEntry M j i = -Real.cos θ := by rw [cEntry_symm, hcij]
    suffices hrec : ∀ r : ℕ,
        titsRep cs (cs.wordProd (alternatingWord i j r)) (Pi.single i 1) =
          (if Even r then chebS θ (r + 1 : ℤ) • Pi.single i 1 + chebS θ (r : ℤ) • Pi.single j 1
           else chebS θ (r : ℤ) • Pi.single i 1 + chebS θ (r + 1 : ℤ) • Pi.single j 1) by
      rw [hrec k]
      have hnonneg : ∀ r : ℕ, r ≤ m → 0 ≤ chebS θ (r : ℤ) := by
        intro r hr
        unfold chebS
        apply div_nonneg
        · apply Real.sin_nonneg_of_nonneg_of_le_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hle : (r : ℝ) / (m : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr (by exact_mod_cast hr)
            nlinarith [Real.pi_pos]
        · exact Real.sin_nonneg_of_nonneg_of_le_pi (le_of_lt hθ_pos) (le_of_lt hθ_lt)
      have hpos : ∀ r : ℕ, 0 < r → r < m → 0 < chebS θ (r : ℤ) := by
        intro r hr0 hrm
        unfold chebS
        apply div_pos
        · apply Real.sin_pos_of_pos_of_lt_pi
          · positivity
          · have : ((r : ℤ) : ℝ) * θ = ((r : ℝ) / (m : ℝ)) * Real.pi := by simp [θ]; ring
            rw [this]
            have hlt : (r : ℝ) / (m : ℝ) < 1 := (div_lt_one (by positivity)).mpr (by exact_mod_cast hrm)
            nlinarith [Real.pi_pos]
        · exact Real.sin_pos_of_pos_of_lt_pi hθ_pos hθ_lt
      have h_or : 0 < chebS θ (k : ℤ) ∨ 0 < chebS θ ((k + 1 : ℕ) : ℤ) := by
        by_cases hk0 : k = 0
        · right; subst hk0; exact hpos 1 (by omega) (by omega)
        · left; exact hpos k (by omega) hkm
      have hk_cast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even k
      · refine ⟨chebS θ (k + 1 : ℤ), chebS θ (k : ℤ),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact h_or.symm, ?_⟩
        simp [he]
      · refine ⟨chebS θ (k : ℤ), chebS θ (k + 1 : ℤ),
          hnonneg k (by omega),
          by rw [← hk_cast]; exact hnonneg (k + 1) (by omega),
          by rw [← hk_cast]; exact h_or, ?_⟩
        simp [he]
    intro r
    induction r with
    | zero => simp [alternatingWord, chebS_one θ hsin, chebS_zero]
    | succ r ih =>
      rw [alternatingWord_succ', wordProd_cons, map_mul, Module.End.mul_apply, titsRep_simple, ih]
      have hrec_step := chebS_rec θ hsin (r + 1 : ℤ)
      have he1 : ((r + 1 : ℤ) + 1) = (((r + 1 : ℕ) : ℤ) + 1) := by push_cast; ring
      have he2 : ((r + 1 : ℤ) - 1) = (r : ℤ) := by ring
      rw [he1, he2] at hrec_step
      have hrc : ((r + 1 : ℕ) : ℤ) = (r : ℤ) + 1 := by push_cast; rfl
      by_cases he : Even r
      · have he' : ¬ Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcji, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij, hrc]
        · simp [htj, Ne.symm hij]; rw [← he1] at hrec_step; linarith
        · simp [hti, htj]
      · have he' : Even (r + 1) := by simpa [Nat.even_add_one] using he
        simp only [he, he', ↓reduceIte]
        rw [sRefl_apply, bilin_add, bilin_smul, bilin_smul,
          bilin_single, bilin_single, hcij, cEntry_self]
        ext t
        by_cases hti : t = i <;> by_cases htj : t = j
        · exfalso; exact hij (hti.symm.trans htj)
        · simp [hti, hij]; rw [← he1] at hrec_step; linarith
        · simp [htj, Ne.symm hij, hrc]
        · simp [hti, htj]

omit [Fintype B] [DecidableEq B] in
private lemma peel_dihedral {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {i j : B} (hij : i ≠ j) (w : W)
    (hni : ¬ cs.IsRightDescent w i) :
    ∃ (u : W) (k : ℕ),
      w = u * cs.wordProd (alternatingWord i j k) ∧
      cs.length w = cs.length u + k ∧
      ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
      (M i j = 0 ∨ k < M i j) := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ (i j : B), i ≠ j → ∀ w : W, cs.length w = n →
      ¬ cs.IsRightDescent w i →
      ∃ (u : W) (k : ℕ),
        w = u * cs.wordProd (alternatingWord i j k) ∧
        cs.length w = cs.length u + k ∧
        ¬ cs.IsRightDescent u i ∧ ¬ cs.IsRightDescent u j ∧
        (M i j = 0 ∨ k < M i j) from hgen (cs.length w) i j hij w rfl hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro i j hij w hlen hni
    by_cases hnj : ¬ cs.IsRightDescent w j
    · refine ⟨w, 0, by simp [alternatingWord], by simp, hni, hnj, ?_⟩
      by_cases hm : M i j = 0
      · exact Or.inl hm
      · exact Or.inr (Nat.pos_of_ne_zero hm)
    · push Not at hnj
      set w' := w * cs.simple j
      have hlen' : cs.length w' + 1 = cs.length w := cs.isRightDescent_iff.mp hnj
      have hnj' : ¬ cs.IsRightDescent w' j :=
        (cs.isRightDescent_iff_not_isRightDescent_mul).mp hnj
      obtain ⟨u, k, hw', hlu', hnu_j, hnu_i, _⟩ :=
        ih (cs.length w') (by omega) j i (Ne.symm hij) w' rfl hnj'
      have hw : w = u * cs.wordProd (alternatingWord i j (k + 1)) := by
        have h1 : w = w' * cs.simple j := by simp [w', mul_assoc]
        rw [h1, hw', mul_assoc, ← wordProd_concat, alternatingWord_succ]
      have hlu : cs.length w = cs.length u + (k + 1) := by omega
      have hkm : M i j = 0 ∨ k + 1 < M i j := by
        by_cases hm : M i j = 0
        · exact Or.inl hm
        · right
          by_contra hge
          push Not at hge
          have hred : cs.IsReduced (alternatingWord i j (k + 1)) := by
            unfold CoxeterSystem.IsReduced
            have hle := cs.length_wordProd_le (alternatingWord i j (k + 1))
            have hlen_alt := length_alternatingWord i j (k + 1)
            have hge' : cs.length w ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (k + 1))) := by
              rw [hw]; exact cs.length_mul_le _ _
            omega
          by_cases hgt : M i j < k + 1
          · exact cs.not_isReduced_alternatingWord i j hm hgt hred
          · have heq : k + 1 = M i j := by omega
            have hbraid : cs.wordProd (alternatingWord i j (k + 1)) =
                cs.wordProd (alternatingWord j i (M i j)) := by
              rw [heq]; simpa [braidWord, M.symmetric i j] using cs.wordProd_braidWord_eq i j
            have hmpos : 0 < M i j := Nat.pos_of_ne_zero hm
            have hwi : w * cs.simple i = u * cs.wordProd (alternatingWord i j (M i j - 1)) := by
              rw [hw, hbraid, mul_assoc]
              congr 1
              have hsucc : M i j = (M i j - 1) + 1 := by omega
              conv_lhs => rw [hsucc, alternatingWord_succ, wordProd_concat]
              simp [mul_assoc]
            have hlt : cs.length (w * cs.simple i) < cs.length w := by
              rw [hwi]
              calc cs.length (u * cs.wordProd (alternatingWord i j (M i j - 1)))
                _ ≤ cs.length u + cs.length (cs.wordProd (alternatingWord i j (M i j - 1))) :=
                    cs.length_mul_le _ _
                _ ≤ cs.length u + (alternatingWord i j (M i j - 1)).length :=
                    Nat.add_le_add_left (cs.length_wordProd_le _) _
                _ = cs.length u + (M i j - 1) := by rw [length_alternatingWord]
                _ < cs.length u + (k + 1) := by omega
                _ = cs.length w := hlu.symm
            exact hni hlt
      exact ⟨u, k + 1, hw, hlu, hnu_i, hnu_j, hkm⟩

private theorem titsRep_pos_of_not_isRightDescent {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) (hni : ¬ cs.IsRightDescent w i) :
    IsPosVec (titsRep cs w (Pi.single i 1)) := by
  classical
  suffices hgen : ∀ n : ℕ, ∀ w : W, cs.length w = n → ∀ i : B,
      ¬ cs.IsRightDescent w i → IsPosVec (titsRep cs w (Pi.single i 1)) from
    hgen (cs.length w) w rfl i hni
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen i hni
    by_cases hw1 : w = 1
    · subst hw1; simpa using isPosVec_single i
    · obtain ⟨j, hj⟩ := cs.exists_rightDescent_of_ne_one hw1
      have hij : i ≠ j := fun h => hni (h ▸ hj)
      obtain ⟨u, k, hw, hlu, hnu_i, hnu_j, hkm⟩ := peel_dihedral cs hij w hni
      have hk_pos : 0 < k := by
        by_contra hk0
        have hk0' : k = 0 := by omega
        subst hk0'
        simp [alternatingWord] at hw
        exact hnu_j (hw ▸ hj)
      have hlu_lt : cs.length u < n := by omega
      have hpi : IsPosVec (titsRep cs u (Pi.single i 1)) := ih (cs.length u) hlu_lt u rfl i hnu_i
      have hpj : IsPosVec (titsRep cs u (Pi.single j 1)) := ih (cs.length u) hlu_lt u rfl j hnu_j
      obtain ⟨a, b, ha, hb, hab, halt⟩ := titsRep_alternatingWord_pos cs hij hkm
      rw [hw, map_mul, Module.End.mul_apply, halt, map_add, map_smul, map_smul]
      exact isPosVec_add_smul hpi hpj ha hb hab

omit [Fintype B] [DecidableEq B] in
private def IsNegVec (v : B → ℝ) : Prop :=
  IsPosVec (-v)

private lemma eq_smul_single_of_pos_of_sRefl_neg (M : CoxeterMatrix B) {a : B} {v : B → ℝ}
    (hp : IsPosVec v) (hn : IsNegVec (sRefl M a v)) :
    ∃ c : ℝ, 0 < c ∧ v = c • Pi.single a (1 : ℝ) := by
  have hzero : ∀ k : B, k ≠ a → v k = 0 := by
    intro k hka
    have h1 : 0 ≤ v k := hp.1 k
    have h2 : 0 ≤ -(sRefl M a v k) := hn.1 k
    simp only [sRefl_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply,
      if_neg hka, mul_zero, sub_zero] at h2
    linarith
  have hva_pos : 0 < v a := by
    by_contra hle
    push Not at hle
    have hva0 : v a = 0 := le_antisymm hle (hp.1 a)
    apply hp.2; ext k
    by_cases hka : k = a
    · exact hka ▸ hva0
    · exact hzero k hka
  refine ⟨v a, hva_pos, ?_⟩
  ext k
  by_cases hka : k = a
  · subst hka; simp
  · simp [hka, hzero k hka]

private lemma sRefl_single_self (M : CoxeterMatrix B) (b : B) :
    sRefl M b (Pi.single b (1 : ℝ)) = -(Pi.single b (1 : ℝ)) := by
  rw [sRefl_apply, bilin_single, cEntry_self]
  ext k; simp [Pi.single_apply]; split_ifs <;> ring

private lemma titsRep_root_pos_or_neg {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (u : W) (b : B) :
    IsPosVec (titsRep cs u (Pi.single b 1)) ∨ IsNegVec (titsRep cs u (Pi.single b 1)) := by
  classical
  by_cases h : cs.IsRightDescent u b
  · right
    set u' := u * cs.simple b
    have hni' : ¬ cs.IsRightDescent u' b :=
      (cs.isRightDescent_iff_not_isRightDescent_mul).mp h
    have hpos := titsRep_pos_of_not_isRightDescent cs u' b hni'
    have heq : -(titsRep cs u (Pi.single b 1)) = titsRep cs u' (Pi.single b 1) := by
      have hu : u' = u * cs.simple b := rfl
      rw [hu, map_mul, Module.End.mul_apply, titsRep_simple, sRefl_single_self, map_neg]
    unfold IsNegVec
    rw [heq]
    exact hpos
  · left; exact titsRep_pos_of_not_isRightDescent cs u b h

private def bilinForm (M : CoxeterMatrix B) (v y : B → ℝ) : ℝ :=
  ∑ i : B, v i * bilin M i y

private lemma bilinForm_sRefl (M : CoxeterMatrix B) (k : B) (v y : B → ℝ) :
    bilinForm M (sRefl M k v) (sRefl M k y) = bilinForm M v y := by
  unfold bilinForm
  have h1 : ∀ i : B, sRefl M k v i * bilin M i (sRefl M k y) =
      v i * bilin M i y - 2 * cEntry M i k * v i * bilin M k y -
      (if i = k then 2 * bilin M k v * bilin M k y -
        4 * cEntry M k k * bilin M k v * bilin M k y else 0) := by
    intro i
    rw [sRefl_apply, bilin_sRefl]
    simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply]
    by_cases hik : i = k
    · subst hik; rw [if_pos rfl, if_pos rfl, cEntry_self]; ring
    · rw [if_neg hik, if_neg hik]; ring
  simp only [h1, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte,
    cEntry_self]
  have hsum : ∑ i : B, 2 * cEntry M i k * v i * bilin M k y = 2 * bilin M k v * bilin M k y := by
    calc ∑ i : B, 2 * cEntry M i k * v i * bilin M k y
      _ = (∑ i : B, cEntry M k i * v i) * (2 * bilin M k y) := by
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [cEntry_symm]; ring
      _ = 2 * bilin M k v * bilin M k y := by unfold bilin; ring
  rw [hsum]; ring

private theorem bilinForm_titsRep {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (x : W) (v y : B → ℝ) :
    bilinForm M (titsRep cs x v) (titsRep cs x y) = bilinForm M v y := by
  obtain ⟨ω, rfl⟩ := cs.wordProd_surjective x
  induction ω generalizing v y with
  | nil => simp
  | cons k ω ih =>
    rw [wordProd_cons, map_mul, Module.End.mul_apply, Module.End.mul_apply, titsRep_simple]
    rw [bilinForm_sRefl, ih]

private lemma bilinForm_single_self (M : CoxeterMatrix B) (i : B) :
    bilinForm M (Pi.single i (1 : ℝ)) (Pi.single i (1 : ℝ)) = 1 := by
  unfold bilinForm
  simp [Pi.single_apply, bilin_single, cEntry_self]

private lemma bilinForm_root {W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) (w : W) (i : B) :
    bilinForm M (titsRep cs w (Pi.single i 1)) (titsRep cs w (Pi.single i 1)) = 1 := by
  rw [bilinForm_titsRep, bilinForm_single_self]

end TitsRep

end Geometry223

end

open OMA.S_arxiv_2502_05875 RankTwoBiclosed222

namespace RootWall222

variable {I : Type} {M : CoxeterMatrix I} {i : I} {v u : RootSpace I}

/-- Positive roots off the simple root stay positive. -/
def Away {I : Type} (M : CoxeterMatrix I) : Prop :=
  ∀ (i : I) (v : RootSpace I), v ∈ positiveRoots M → v ≠ simpleRoot i →
    reflect M v i ∈ positiveRoots M

theorem flip_simple (M : CoxeterMatrix I) (i : I) :
    reflect M (simpleRoot i) i = -simpleRoot i := by
  classical
  rw [reflect, simpleRoot_eq_single, Finsupp.sum_single_index (zero_mul _),
    cartan_diag,one_mul]
  module

theorem neg_simple_out (M : CoxeterMatrix I) (i : I) :
    -simpleRoot i ∉ positiveRoots M := by
  classical
  intro h
  have g := h.1 i
  rw [Finsupp.neg_apply,simpleRoot_eq_single,Finsupp.single_eq_same] at g
  norm_num at g

theorem never_simple (hv : v ∈ positiveRoots M) (i : I) :
    reflect M v i ≠ simpleRoot i := by
  intro eq
  have t := congrArg (fun u => reflect M u i) eq
  change reflect M (reflect M v i) i = reflect M (simpleRoot i) i at t
  rw [reflect_involutive,flip_simple] at t
  exact neg_simple_out M i (t ▸ hv)

theorem reflect_pair (M : CoxeterMatrix I) (i : I)
    (u v : RootSpace I) (a b : ℝ) :
    reflect M (a • u + b • v) i = a • reflect M u i + b • reflect M v i := by
  have sm (v : RootSpace I) (a : ℝ) :
      (a • v).sum (fun j z => z * cartan M j i) =
        a • v.sum (fun j z => z * cartan M j i) := by
    rw [Finsupp.sum_smul_index (fun _ => zero_mul _), Finsupp.smul_sum]
    simp only [smul_eq_mul, mul_assoc]
  unfold reflect
  rw [Finsupp.sum_add_index' (fun _ => zero_mul _) (fun _ _ _ => add_mul _ _ _),
    sm,sm]
  simp only [smul_eq_mul]
  module

theorem neg_ray_out {a : ℝ} (ha : 0 ≤ a) (M : CoxeterMatrix I) (i : I) :
    a • (-simpleRoot i) ∉ positiveRoots M := by
  classical
  intro h
  have g := h.1 i
  rw [Finsupp.smul_apply,Finsupp.neg_apply,simpleRoot_eq_single,
    Finsupp.single_eq_same,smul_eq_mul] at g
  have z : a = 0 := by linarith
  exact ne_zero_of_mem_positiveRoots h (by rw [z,zero_smul])

def toggle (M : CoxeterMatrix I) (i : I) (X : Set (RootSpace I)) :=
  {v | v ∈ positiveRoots M ∧ (v = simpleRoot i → simpleRoot i ∉ X) ∧
    (v ≠ simpleRoot i → reflect M v i ∈ X)}

theorem toggle_on (M : CoxeterMatrix I) (i : I) (X : Set (RootSpace I)) :
    simpleRoot i ∈ toggle M i X ↔ simpleRoot i ∉ X :=
  ⟨fun h => h.2.1 rfl,fun h => ⟨simpleRoot_mem_positiveRoots M i,
    fun _ => h, fun g => (g rfl).elim⟩⟩

theorem toggle_off (X : Set (RootSpace I)) (hv : v ∈ positiveRoots M)
    (ne : v ≠ simpleRoot i) : v ∈ toggle M i X ↔ reflect M v i ∈ X :=
  ⟨fun h => h.2.2 ne,fun h => ⟨hv,fun e => (ne e).elim, fun _ => h⟩⟩

theorem toggle_compl (a : Away M) (i : I) (X : Set (RootSpace I)) :
    positiveRoots M \ toggle M i X = toggle M i (positiveRoots M \ X) := by
  ext v
  by_cases hv : v ∈ positiveRoots M
  · by_cases ne : v = simpleRoot i
    · subst v
      simp only [Set.mem_sdiff,toggle_on,hv,true_and]
    · simp only [Set.mem_sdiff, toggle_off _ hv ne, hv, a i v hv ne, true_and]
  · exact iff_of_false (fun h => hv h.1) (fun h => hv h.1)

end RootWall222

open OMA.S_arxiv_2502_05875 RankTwoBiclosed222

namespace RootWall222

variable {I : Type} {M : CoxeterMatrix I} {i : I} {v u : RootSpace I}
  {a b : ℝ} {X : Set (RootSpace I)}

theorem toggle_mixed (p : Away M)
    (hc : ClosedInRoots (positiveRoots M) (positiveRoots M \ X))
    (hi : simpleRoot i ∉ X) (hv : v ∈ toggle M i X)
    (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hz : a • simpleRoot i + b • v ∈ positiveRoots M) :
    a • simpleRoot i + b • v ∈ toggle M i X := by
  by_cases ne : a • simpleRoot i + b • v = simpleRoot i
  · rw [ne,toggle_on]
    exact hi
  rw [toggle_off _ hz ne]
  have hr := p i _ hz ne
  rw [reflect_pair,flip_simple] at hr ⊢
  have nb : b ≠ 0 := by
    intro e
    rw [e,zero_smul,add_zero] at hr
    exact neg_ray_out ha M i hr
  have nv : v ≠ simpleRoot i := by
    intro e
    rw [e,flip_simple,← add_smul] at hr
    exact neg_ray_out (add_nonneg ha hb) M i hr
  by_contra no
  have e : b⁻¹ • (a • (-simpleRoot i) + b • reflect M v i) +
      (b⁻¹ * a) • simpleRoot i = reflect M v i := by
    rw [smul_add, inv_smul_smul₀ nb]
    module
  have z := hc _ _ ⟨hr,no⟩ ⟨simpleRoot_mem_positiveRoots M i,hi⟩ b⁻¹ (b⁻¹ * a)
    (inv_nonneg.mpr hb) (mul_nonneg (inv_nonneg.mpr hb) ha)
    (by rw [e]; exact p i v hv.1 nv)
  rw [e] at z
  exact z.2 (hv.2.2 nv)

theorem toggle_closed (p : Away M)
    (sub : X ⊆ positiveRoots M) (h : ClosedInRoots (positiveRoots M) X)
    (hc : ClosedInRoots (positiveRoots M) (positiveRoots M \ X)) (i : I) :
    ClosedInRoots (positiveRoots M) (toggle M i X) := by
  intro u v hu hv a b ha hb hz
  by_cases eu : u = simpleRoot i
  · subst u
    exact toggle_mixed p hc (hu.2.1 rfl) hv ha hb hz
  by_cases ev : v = simpleRoot i
  · subst v
    rw [add_comm] at hz ⊢
    exact toggle_mixed p hc (hv.2.1 rfl) hu hb ha hz
  have ru := hu.2.2 eu
  have rv := hv.2.2 ev
  have ne : a • u + b • v ≠ simpleRoot i := by
    intro e
    have g := reflect_pair M i u v a b
    rw [e,flip_simple] at g
    apply neg_simple_out M i
    refine ⟨?_,?_⟩
    · intro j
      rw [g, Finsupp.add_apply,Finsupp.smul_apply,Finsupp.smul_apply]
      exact add_nonneg (mul_nonneg ha ((sub ru).1 j)) (mul_nonneg hb ((sub rv).1 j))
    · exact ⟨i,[i],flip_simple M i⟩
  rw [toggle_off _ hz ne,reflect_pair]
  exact h _ _ ru rv a b ha hb (by rw [← reflect_pair]; exact p i _ hz ne)

def turn (p : Away M) (i : I) (x : Biclosed M) : Biclosed M := by
  refine ⟨toggle M i x.val,fun _ h => h.1,toggle_closed p x.2.1 x.2.2.1 x.2.2.2 i,?_⟩
  rw [toggle_compl p]
  apply toggle_closed p Set.sdiff_subset x.2.2.2
  rw [Set.sdiff_sdiff_cancel_left x.2.1]
  exact x.2.2.1

theorem turn_turn (p : Away M) (i : I) (x : Biclosed M) :
    turn p i (turn p i x) = x := by
  apply Subtype.ext
  ext v
  change v ∈ toggle M i (toggle M i x.val) ↔ _
  by_cases hv : v ∈ positiveRoots M
  · by_cases ne : v = simpleRoot i
    · subst v
      rw [toggle_on,toggle_on,not_not]
    · rw [toggle_off _ hv ne,toggle_off _ (p i v hv ne) (never_simple hv i),
        reflect_involutive]
  · exact iff_of_false (fun h => hv h.1) (fun h => hv (x.2.1 h))

end RootWall222

open OMA.S_arxiv_2502_05875 RankTwoBiclosed222 Refinement222

namespace RootWall222

variable {I : Type} {M : CoxeterMatrix I} {i : I} {x y : Biclosed M}

/-- The elementary local requirement. No condition on other covers. -/
def SimpleSteps (M : CoxeterMatrix I) : Prop :=
  ∀ (i : I) (x y : Biclosed M), simpleRoot i ∉ x.val → simpleRoot i ∈ y.val →
    x ⋖ y → ∀ v ∈ y.val, v ≠ simpleRoot i → v ∈ x.val

theorem turn_mono (p : Away M) (side : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ y.val)
    (sub : x.val ⊆ y.val) : (turn p i x).val ⊆ (turn p i y).val :=
  fun _ h => ⟨h.1,fun e a => h.2.1 e (side.mpr a),fun e => sub (h.2.2 e)⟩

theorem turn_cross (p : Away M) (hx : simpleRoot i ∉ x.val) (hy : simpleRoot i ∈ y.val)
    (sub : x.val ⊆ y.val) : x.val ⊆ (turn p i y).val := by
  intro v hv
  have ne : v ≠ simpleRoot i := fun e => hx (e ▸ hv)
  have hr := x.2.1 hv
  have hp := p i v hr ne
  apply (toggle_off _ hr ne).mpr
  let c := v.sum fun j z => z * cartan M j i
  rcases le_total c 0 with hc|hc
  · have eq : (1:ℝ) • v + (-c) • simpleRoot i = reflect M v i := by
      rw [one_smul,neg_smul,← sub_eq_add_neg]
      rfl
    rw [← eq]
    exact y.2.2.1 _ _ (sub hv) hy _ _ zero_le_one (neg_nonneg.mpr hc) (eq.symm ▸ hp)
  · apply sub
    by_contra no
    have eq : (1:ℝ) • reflect M v i + c • simpleRoot i = v := by
      rw [one_smul,reflect, sub_add_cancel]
    have h := x.2.2.2 _ _ ⟨hp,no⟩ ⟨simpleRoot_mem_positiveRoots M i,hx⟩ _ _
      zero_le_one hc (by rw [eq]; exact hr)
    rw [eq] at h
    exact h.2 hv

theorem turn_step (p : Away M) (c : SimpleSteps M)
    (hx : simpleRoot i ∉ x.val) (hy : simpleRoot i ∈ y.val)
    (h : x ⋖ y) : turn p i x = y := by
  have cr := turn_cross p hx hy (show x.val ⊆ y.val from h.1.le)
  have flip : simpleRoot i ∈ (turn p i y).val ↔ simpleRoot i ∉ y.val := toggle_on M i _
  have g : (turn p i x).val ⊆ y.val := by
    have h' := turn_mono p (show simpleRoot i ∈ x.val ↔ simpleRoot i ∈ (turn p i y).val
      by rw [flip]; simp [hx,hy]) cr
    rwa [turn_turn] at h'
  apply Subtype.ext
  apply Set.Subset.antisymm g
  intro v hv
  by_cases ne : v = simpleRoot i
  · subst v
    exact (toggle_on M i _).mpr hx
  have t := c i x y hx hy h
  have rv := (cr (t v hv ne)).2.2 ne
  exact (toggle_off _ (y.2.1 hv) ne).mpr (t _ rv (never_simple (y.2.1 hv) i))

theorem turn_up (p : Away M) (i : I) (x : Biclosed M) :
    simpleRoot i ∈ x.val ↔ (turn p i (botBiclosed M)).val ⊆ x.val := by
  constructor
  · intro hx v hv
    by_cases ne : v = simpleRoot i
    · exact ne.symm ▸ hx
    · exact False.elim (hv.2.2 ne)
  · intro sub
    exact sub ((toggle_on M i _).mpr (show simpleRoot i ∉ (botBiclosed M).val by simp [botBiclosed]))

theorem turn_down (p : Away M) (i : I) (x : Biclosed M) :
    simpleRoot i ∉ x.val ↔ x.val ⊆ (turn p i (topBiclosed M)).val := by
  constructor
  · intro hx v hv
    have ne : v ≠ simpleRoot i := fun e => hx (e ▸ hv)
    exact (toggle_off _ (x.2.1 hv) ne).mpr (p i v (x.2.1 hv) ne)
  · intro sub hx
    exact ((toggle_on M i _).mp (sub hx)) (simpleRoot_mem_positiveRoots M i)

theorem root_wall (p : Away M) (c : SimpleSteps M) (L : Lattice (Biclosed M))
    (ord : ∀ a b, L.le a b ↔ a.val ⊆ b.val) (i : I) :
    @Wall (Biclosed M) L (fun x => simpleRoot i ∈ x.val) (turn p i)
      (turn p i (botBiclosed M)) (turn p i (topBiclosed M)) := by
  refine ⟨fun x => (turn_up p i x).trans (ord _ _).symm,
    fun x => (turn_down p i x).trans (ord _ _).symm,
    turn_turn p i,fun x => toggle_on M i _,
    fun {_ _} side sub => (ord _ _).mpr (turn_mono p side ((ord _ _).mp sub)),
    fun {_ _} hx hy sub => (ord _ _).mpr (turn_cross p hx hy ((ord _ _).mp sub)),?_⟩
  intro x y hx hy h
  have lt (x y : Biclosed M) : L.lt x y ↔ x < y := by
    rw [L.lt_iff_le_not_ge,ord,ord,lt_iff_le_not_ge]
    rfl
  exact turn_step p c hx hy
    ⟨(lt _ _).mp h.1, fun {_} t g => h.2 ((lt _ _).mpr t) ((lt _ _).mpr g)⟩

end RootWall222

open OMA.S_arxiv_2502_05875 RankTwoBiclosed222 Refinement222

namespace RootWall222

variable {I : Type} {M : CoxeterMatrix I} {x y : Biclosed M}

/-- A word ending at a positive root may run through negative roots.
Read it backwards and stop as soon as the current root is simple. -/
theorem follow (p : Away M) (i : I) (w : List I) (x y : Biclosed M)
    (test : ∀ (j : I) (t : List I),
      simpleRoot j ∈ (t.foldl (fun u k => turn p k u) x).val ↔
      simpleRoot j ∈ (t.foldl (fun u k => turn p k u) y).val)
    (pos : w.foldl (reflect M) (simpleRoot i) ∈ positiveRoots M) :
    w.foldl (reflect M) (simpleRoot i) ∈ x.val ↔
      w.foldl (reflect M) (simpleRoot i) ∈ y.val := by
  induction w using List.reverseRecOn generalizing x y with
  | nil => exact test i []
  | append_singleton w k ih =>
    rw [List.foldl_append,List.foldl_cons,List.foldl_nil] at pos ⊢
    let u := w.foldl (reflect M) (simpleRoot i)
    by_cases ne : reflect M u k = simpleRoot k
    · change reflect M u k ∈ x.val ↔ reflect M u k ∈ y.val
      rw [ne]
      exact test k []
    have hu := p k _ pos ne
    rw [reflect_involutive] at hu
    have nu := never_simple pos k
    rw [reflect_involutive] at nu
    have t := ih (turn p k x) (turn p k y) (fun j t => test j (k :: t)) hu
    exact (toggle_off x.val hu nu).symm.trans (t.trans (toggle_off y.val hu nu))

theorem reach (p : Away M) (h : x.val ⊂ y.val) :
    ∃ (j : I) (t : List I),
      ¬ (simpleRoot j ∈ (t.foldl (fun u k => turn p k u) x).val ↔
         simpleRoot j ∈ (t.foldl (fun u k => turn p k u) y).val) := by
  obtain ⟨_,v,hy,hx⟩ := Set.ssubset_iff_exists.mp h
  have pos := y.2.1 hy
  obtain ⟨i,w,e⟩ := pos.2
  by_contra! no
  subst v
  exact hx ((follow p i w x y no pos).mpr hy)

/-- A lattice with the elementary simple-crossing condition has the
two semidistributive laws and separating finite complete quotients. -/
theorem consequences (p : Away M) (c : SimpleSteps M) (L : CompleteLattice (Biclosed M))
    (ord : ∀ a b, L.le a b ↔ a.val ⊆ b.val) :
    @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L := by
  apply @wall_criterion (Biclosed M) I L (fun i x => simpleRoot i ∈ x.val)
    (turn p) (fun i => turn p i (botBiclosed M)) (fun i => turn p i (topBiclosed M))
    (root_wall p c L.toLattice ord)
  intro x y le
  apply reach p
  rwa [L.lt_iff_le_not_ge,ord,ord] at le

end RootWall222

open OMA.S_arxiv_2502_05875 RankTwoBiclosed222 Geometry223
open scoped Classical

namespace RootWall222

variable {I : Type} (M : CoxeterMatrix I)

theorem coe_simple (i : I) : ⇑(simpleRoot i) = Pi.single i (1 : ℝ) := by
  ext j
  simp only [simpleRoot_eq_single,Finsupp.single_apply,Pi.single_apply,eq_comm]

theorem entry (i j : I) : cartan M j i = 2 * cEntry M i j := by
  rw [cEntry_symm]
  by_cases e : j = i
  · subst j
    rw [cartan_diag,cEntry_self,mul_one]
  simp only [cartan,cEntry,if_neg e]
  split <;> ring

variable [Fintype I]

theorem coe_reflect (v : RootSpace I) (i : I) :
    ⇑(reflect M v i) = sRefl M i v := by
  have E : v.sum (fun j z => z * cartan M j i) = 2 * bilin M i v := by
    rw [Finsupp.sum_fintype v (fun j z => z * cartan M j i) (fun _ => zero_mul _),bilin,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [entry]
    ring
  rw [reflect,Finsupp.coe_sub,Finsupp.coe_smul,coe_simple,E,sRefl_apply]

theorem coe_word (w : List I) (v : RootSpace I) :
    ⇑(w.foldl (reflect M) v) =
      titsRep M.toCoxeterSystem (M.toCoxeterSystem.wordProd w.reverse) v := by
  induction w generalizing v with
  | nil => simp
  | cons i w ih =>
    rw [List.foldl_cons,ih,List.reverse_cons,CoxeterSystem.wordProd_append,
      CoxeterSystem.wordProd_singleton,map_mul,Module.End.mul_apply,titsRep_simple,coe_reflect]

theorem finite_away : Away M := by
  intro i v hv ne
  let cs := M.toCoxeterSystem
  obtain ⟨j,w,eq⟩ := hv.2
  have rep : titsRep cs (cs.wordProd w.reverse) (Pi.single j (1 : ℝ)) = (v : I → ℝ) := by
    rw [← eq,coe_word,coe_simple]
  have sign := titsRep_root_pos_or_neg cs (cs.simple i * cs.wordProd w.reverse) j
  rw [map_mul,Module.End.mul_apply,rep,titsRep_simple] at sign
  rcases sign with pos | neg
  · refine ⟨?_,?_⟩
    · rw [coe_reflect]
      exact pos.1
    · exact ⟨j,w ++ [i],by rw [List.foldl_append,eq]; rfl⟩
  · have vp : IsPosVec (v : I → ℝ) :=
      ⟨hv.1,fun e => ne_zero_of_mem_positiveRoots hv (Finsupp.ext (fun k => congrFun e k))⟩
    have norm := bilinForm_root cs (cs.wordProd w.reverse) j
    rw [rep] at norm
    obtain ⟨c,hc,he⟩ := eq_smul_single_of_pos_of_sRefl_neg M vp neg
    rw [he] at norm
    simp [bilinForm,Pi.single_apply,bilin_smul,bilin_single,cEntry_self] at norm
    have one : c = 1 := by nlinarith
    rw [one,one_smul,← coe_simple] at he
    exact (ne (Finsupp.ext (fun k => congrFun he k))).elim

end RootWall222

open OMA.S_arxiv_2502_05875

namespace Atom224

open OMA.S_arxiv_2502_05875 RankTwoBiclosed222 RootWall222

variable {I : Type} {M : CoxeterMatrix I} {x y u v : Biclosed M}

/-- Membership in a supremum of a chain comes from a single member.
The empty chain gives the empty biclosed set. -/
theorem chain_up (c : Set (Biclosed M)) (h : IsChain (· ≤ ·) c) :
    ∃ z, IsLUB c z ∧ ∀ x, x ∈ z.val ↔ ∃ w ∈ c, x ∈ w.val := by
  let D := {x | ∃ w ∈ c, x ∈ w.val}
  have sub : D ⊆ positiveRoots M := by
    rintro x ⟨w,_,hx⟩
    exact w.property.1 hx
  have cl : ClosedInRoots (positiveRoots M) D := by
    rintro x y ⟨i,hi,hx⟩ ⟨j,hj,hy⟩ a b ha hb hr
    rcases h.total hi hj with le | le
    · exact ⟨j,hj,j.property.2.1 _ _ ((show i.val ⊆ j.val from le) hx) hy a b ha hb hr⟩
    · exact ⟨i,hi,i.property.2.1 _ _ hx ((show j.val ⊆ i.val from le) hy) a b ha hb hr⟩
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ D) := by
    rintro x y ⟨ux,hx⟩ ⟨uy,hy⟩ a b ha hb hr
    refine ⟨hr,?_⟩
    rintro ⟨j,hj,t⟩
    exact (j.property.2.2 x y ⟨ux,fun h => hx ⟨j,hj,h⟩⟩
      ⟨uy,fun h => hy ⟨j,hj,h⟩⟩ a b ha hb hr).2 t
  refine ⟨⟨D,sub,cl,co⟩,⟨?_,?_⟩,fun _ => Iff.rfl⟩
  · intro j hj x hx
    exact ⟨j,hj,hx⟩
  · intro y hy
    rintro x ⟨j,hj,hx⟩
    exact (show j.val ⊆ y.val from hy hj) hx

/-- Dually, the empty meet is the set of positive roots, and the meet
of every nonempty chain is its ordinary intersection. -/
theorem chain_down (c : Set (Biclosed M)) (h : IsChain (· ≥ ·) c) :
    ∃ z, IsGLB c z ∧ ∀ x, x ∈ z.val ↔ x ∈ positiveRoots M ∧ ∀ w ∈ c, x ∈ w.val := by
  classical
  let D := {x | x ∈ positiveRoots M ∧ ∀ w ∈ c, x ∈ w.val}
  have cl : ClosedInRoots (positiveRoots M) D := by
    rintro x y ⟨_,hx⟩ ⟨_,hy⟩ a b ha hb hr
    exact ⟨hr,fun j hj => j.property.2.1 x y (hx j hj) (hy j hj) a b ha hb hr⟩
  have co : ClosedInRoots (positiveRoots M) (positiveRoots M \ D) := by
    rintro x y ⟨ux,hx⟩ ⟨uy,hy⟩ a b ha hb hr
    have nx : ¬ ∀ w ∈ c, x ∈ w.val := fun H => hx ⟨ux,H⟩
    have ny : ¬ ∀ w ∈ c, y ∈ w.val := fun H => hy ⟨uy,H⟩
    push Not at nx ny
    obtain ⟨i,hi,tx⟩ := nx
    obtain ⟨j,hj,ty⟩ := ny
    refine ⟨hr,fun t => ?_⟩
    rcases h.total hi hj with le | le
    · exact (j.property.2.2 x y ⟨ux,fun q => tx ((show j.val ⊆ i.val from le) q)⟩
        ⟨uy,ty⟩ a b ha hb hr).2 (t.2 _ hj)
    · exact (i.property.2.2 x y ⟨ux,tx⟩
        ⟨uy,fun q => ty ((show i.val ⊆ j.val from le) q)⟩ a b ha hb hr).2 (t.2 _ hi)
  refine ⟨⟨D,fun _ hx => hx.1,cl,co⟩,⟨?_,?_⟩,fun _ => Iff.rfl⟩
  · intro j hj x hx
    exact hx.2 _ hj
  · intro y hy x hx
    exact ⟨y.property.1 hx,fun j hj => (show y.val ⊆ j.val from hy hj) hx⟩

def opp (x : Biclosed M) : Biclosed M :=
  ⟨_,Set.sdiff_subset,x.property.2.2,by
    rw [Set.sdiff_sdiff_cancel_left x.property.1]
    exact x.property.2.1⟩

/-- Four comparable cross-pairs for which none of the four bounds
can move inward on its own. Equality of the entries is allowed. -/
structure Tight (x y u v : Biclosed M) : Prop where
  xu : x ≤ u
  yu : y ≤ u
  xv : x ≤ v
  yv : y ≤ v
  mx : ∀ t, x ≤ t → t ≤ u → t ≤ v → t ≤ x
  my : ∀ t, y ≤ t → t ≤ u → t ≤ v → t ≤ y
  mu : ∀ t, t ≤ u → x ≤ t → y ≤ t → u ≤ t
  mv : ∀ t, t ≤ v → x ≤ t → y ≤ t → v ≤ t

lemma maximize (xu : x ≤ u) (xv : x ≤ v) :
    ∃ a : Biclosed M, x ≤ a ∧ a ≤ u ∧ a ≤ v ∧
      ∀ t, a ≤ t → t ≤ u → t ≤ v → t ≤ a := by
  let S : Set (Biclosed M) := {w | w ≤ u ∧ w ≤ v}
  have step (c : Set (Biclosed M)) (hc : c ⊆ S) (ht : IsChain (· ≤ ·) c)
      (z : Biclosed M) (_hz : z ∈ c) : ∃ t ∈ S, ∀ w ∈ c, w ≤ t := by
    obtain ⟨t,h,_⟩ := chain_up c ht
    exact ⟨t, ⟨h.2 (fun _ hw => (hc hw).1),h.2 (fun _ hw => (hc hw).2)⟩, h.1⟩
  obtain ⟨a, xa, ha⟩ := zorn_le_nonempty₀ S step x ⟨xu,xv⟩
  exact ⟨a,xa,ha.1.1,ha.1.2,fun _ ar ru rv => ha.2 ⟨ru,rv⟩ ar⟩

lemma minimize (xu : x ≤ u) (yu : y ≤ u) :
    ∃ b : Biclosed M, b ≤ u ∧ x ≤ b ∧ y ≤ b ∧
      ∀ t, t ≤ b → x ≤ t → y ≤ t → b ≤ t := by
  let S : Set (Biclosed M) := {w | x ≤ w ∧ y ≤ w}
  have step (c : Set (Biclosed M)) (hc : c ⊆ S) (ht : IsChain (· ≥ ·) c)
      (z : Biclosed M) (_hz : z ∈ c) : ∃ t ∈ S, ∀ w ∈ c, t ≤ w := by
    obtain ⟨t,h,_⟩ := chain_down c ht
    exact ⟨t, ⟨h.2 (fun _ hw => (hc hw).1),h.2 (fun _ hw => (hc hw).2)⟩, h.1⟩
  obtain ⟨b, bu, hb⟩ := zorn_le_nonempty₀ (α := (Biclosed M)ᵒᵈ) S step u ⟨xu,yu⟩
  exact ⟨b,bu,hb.1.1,hb.1.2,fun _ rb xr yr => hb.2 ⟨xr,yr⟩ rb⟩

theorem tighten (xu : x ≤ u) (yu : y ≤ u) (xv : x ≤ v) (yv : y ≤ v) :
    ∃ a b c d : Biclosed M, x ≤ a ∧ y ≤ b ∧ c ≤ u ∧ d ≤ v ∧ Tight a b c d := by
  obtain ⟨a,xa,au,av,ma⟩ := maximize xu xv
  obtain ⟨b,yb,bu,bv,mb⟩ := maximize yu yv
  obtain ⟨c,cu,ac,bc,mc⟩ := minimize au bu
  obtain ⟨d,dv,ad,bd,md⟩ := minimize av bv
  exact ⟨a,b,c,d,xa,yb,cu,dv,ac,bc,ad,bd,
    fun t at' tc td => ma t at' (tc.trans cu) (td.trans dv),
    fun t bt tc td => mb t bt (tc.trans cu) (td.trans dv),mc,md⟩

/-- Any two upper bounds introducing the same new simple root
admit some common strict increase. The increase need not contain
the simple root. -/
def Grow (M : CoxeterMatrix I) : Prop :=
  ∀ (i : I) (x u v : Biclosed M), x ≤ u → x ≤ v →
    simpleRoot i ∉ x.val → simpleRoot i ∈ u.val → simpleRoot i ∈ v.val →
      ∃ z, x < z ∧ z ≤ u ∧ z ≤ v

lemma contravariant (h : x ≤ y) : opp y ≤ opp x :=
  fun _ hs => ⟨hs.1,fun t => hs.2 (h t)⟩

lemma opp_opp (x : Biclosed M) : opp (opp x) = x :=
  Subtype.ext (Set.sdiff_sdiff_cancel_left x.property.1)

theorem shrink (e : Grow M) (i : I) (xu : x ≤ u) (yu : y ≤ u)
    (hu : simpleRoot i ∈ u.val) (hx : simpleRoot i ∉ x.val)
    (hy : simpleRoot i ∉ y.val) :
    ∃ z, z < u ∧ x ≤ z ∧ y ≤ z := by
  obtain ⟨z,uz,zx,zy⟩ := e i (opp u) (opp x) (opp y) (contravariant xu)
    (contravariant yu) (fun h => h.2 hu)
    ⟨simpleRoot_mem_positiveRoots M i,hx⟩ ⟨simpleRoot_mem_positiveRoots M i,hy⟩
  have zu := contravariant uz.le
  have xz := contravariant zx
  have yz := contravariant zy
  rw [opp_opp] at zu xz yz
  refine ⟨opp z,lt_of_le_not_ge zu ?_,xz,yz⟩
  intro le
  have h := contravariant le
  rw [opp_opp] at h
  exact uz.not_ge h

lemma same_bit (e : Grow M) (i : I)
    (xu : x ≤ u) (yu : y ≤ u) (xv : x ≤ v) (yv : y ≤ v)
    (mx : ∀ t, x ≤ t → t ≤ u → t ≤ v → t ≤ x)
    (mu : ∀ t, t ≤ u → x ≤ t → y ≤ t → u ≤ t) :
    simpleRoot i ∈ x.val ↔ simpleRoot i ∈ u.val := by
  refine ⟨fun h => xu h,?_⟩
  intro hu
  by_contra hx
  by_cases hv : simpleRoot i ∈ v.val
  · obtain ⟨t,xt,tu,tv⟩ := e i x u v xu xv hx hu hv
    exact xt.not_ge (mx t xt.le tu tv)
  · obtain ⟨t,tu,xt,yt⟩ := shrink e i xu yu hu hx (fun h => hv (yv h))
    exact tu.not_ge (mu t tu.le xt yt)

theorem Tight.bits (h : Tight x y u v) (e : Grow M) (i : I) :
    (simpleRoot i ∈ x.val ↔ simpleRoot i ∈ u.val) ∧
    (simpleRoot i ∈ y.val ↔ simpleRoot i ∈ u.val) ∧
    (simpleRoot i ∈ x.val ↔ simpleRoot i ∈ v.val) ∧
    (simpleRoot i ∈ y.val ↔ simpleRoot i ∈ v.val) := by
  have a := same_bit e i h.xu h.yu h.xv h.yv h.mx h.mu
  have b := same_bit e i h.yu h.xu h.yv h.xv h.my (fun t tu yt xt => h.mu t tu xt yt)
  have c := same_bit e i h.xv h.yv h.xu h.yu (fun t xt tv tu => h.mx t xt tu tv) h.mv
  exact ⟨a,b,c,b.trans (a.symm.trans c)⟩

/-- The whole interval between points of one half stays in it. -/
theorem interval (p : Away M) (i : I)
    (side : simpleRoot i ∈ x.val ↔ simpleRoot i ∈ u.val)
    {t : Biclosed M} (xt : turn p i x ≤ t) (tu : t ≤ turn p i u) :
    x ≤ turn p i t ∧ turn p i t ≤ u := by
  have eq : simpleRoot i ∈ (turn p i x).val ↔ simpleRoot i ∈ (turn p i u).val :=
    (toggle_on M i _).trans ((not_congr side).trans (toggle_on M i _).symm)
  have ex : simpleRoot i ∈ (turn p i x).val ↔ simpleRoot i ∈ t.val :=
    ⟨fun h => xt h,fun h => eq.mpr (tu h)⟩
  have a : turn p i (turn p i x) ≤ turn p i t :=
    turn_mono p ex (show (turn p i x).val ⊆ t.val from xt)
  have b : turn p i t ≤ turn p i (turn p i u) :=
    turn_mono p (ex.symm.trans eq) (show t.val ⊆ (turn p i u).val from tu)
  rw [turn_turn] at a b
  exact ⟨a,b⟩

theorem Tight.move (h : Tight x y u v) (e : Grow M) (p : Away M) (i : I) :
    Tight (turn p i x) (turn p i y) (turn p i u) (turn p i v) := by
  obtain ⟨a,b,c,d⟩ := h.bits e i
  have eq {s t : Biclosed M} (ts : s ≤ turn p i t) (st : turn p i t ≤ s) :
      turn p i s = t := by rw [le_antisymm ts st,turn_turn]
  refine ⟨turn_mono p a (show x.val ⊆ u.val from h.xu),
    turn_mono p b (show y.val ⊆ u.val from h.yu),
    turn_mono p c (show x.val ⊆ v.val from h.xv),
    turn_mono p d (show y.val ⊆ v.val from h.yv),?_,?_,?_,?_⟩
  · intro t xt tu tv
    obtain ⟨xt',tu'⟩ := interval p i a xt tu
    exact (eq xt' (h.mx _ xt' tu' (interval p i c xt tv).2)).ge
  · intro t yt tu tv
    obtain ⟨yt',tu'⟩ := interval p i b yt tu
    exact (eq yt' (h.my _ yt' tu' (interval p i d yt tv).2)).ge
  · intro t tu xt yt
    obtain ⟨xt',tu'⟩ := interval p i a xt tu
    exact (eq (h.mu _ tu' xt' (interval p i b yt tu).1) tu').le
  · intro t tv xt yt
    obtain ⟨xt',tv'⟩ := interval p i c xt tv
    exact (eq (h.mv _ tv' xt' (interval p i d yt tv).1) tv').le

/-- Repeated same-side reflections would preserve a nontrivial
tight configuration until one of its simple coordinates differed. -/
theorem Tight.collapse [Fintype I] (h : Tight x y u v) (e : Grow M) : x = u := by
  let p := finite_away M
  by_contra no
  obtain ⟨j,w,sep⟩ := reach p (show x.val ⊂ u.val from (lt_of_le_of_ne h.xu no : x < u))
  induction w generalizing x y u v with
  | nil => exact sep (h.bits e j).1
  | cons i w ih =>
    have ne : turn p i x ≠ turn p i u :=
      fun g => no ((show Function.Involutive (turn p i) from turn_turn p i).injective g)
    exact ih (h.move e p i) ne sep

theorem interpolate [Fintype I] (e : Grow M) :
    ∀ x y u v : Biclosed M, x ≤ u → y ≤ u → x ≤ v → y ≤ v →
      ∃ z, x ≤ z ∧ y ≤ z ∧ z ≤ u ∧ z ≤ v := by
  intro x y u v xu yu xv yv
  obtain ⟨a,b,c,d,xa,yb,cu,dv,t⟩ := tighten xu yu xv yv
  have eq := t.collapse e
  exact ⟨a,xa,(yb.trans t.yu).trans eq.ge,t.xu.trans cu,t.xv.trans dv⟩

section
variable {A : Type*} [PartialOrder A]


/-- Binary interpolation makes a minimal common upper bound least.
In a chain-complete order we can then take arbitrary suprema by a second
application of Zorn to the lower bounds of the set of upper bounds. -/
theorem complete_of_interpolation
    (up : ∀ c : Set A, IsChain (· ≤ ·) c → ∃ z, IsLUB c z)
    (down : ∀ c : Set A, IsChain (· ≥ ·) c → ∃ z, IsGLB c z)
    (ip : ∀ x y u v : A, x ≤ u → y ≤ u → x ≤ v → y ≤ v →
      ∃ z, x ≤ z ∧ y ≤ z ∧ z ≤ u ∧ z ≤ v) :
    ∃ L : CompleteLattice A, ∀ x y : A, L.le x y ↔ x ≤ y := by
  have two (x y : A) : ∃ z, x ≤ z ∧ y ≤ z ∧ ∀ u, x ≤ u → y ≤ u → z ≤ u := by
    let T : Set A := {z | x ≤ z ∧ y ≤ z}
    have chain (c : Set A) (hc : c ⊆ T) (ht : IsChain (· ≥ ·) c) :
        ∃ z ∈ T, ∀ w ∈ c, z ≤ w := by
      obtain ⟨z, hz⟩ := down c ht
      exact ⟨z, ⟨hz.2 (fun _ hw => (hc hw).1), hz.2 (fun _ hw => (hc hw).2)⟩, hz.1⟩
    obtain ⟨z, hz⟩ := zorn_le₀ (α := Aᵒᵈ) T chain
    have hz' : z ∈ T := hz.1
    refine ⟨z, hz'.1, hz'.2, ?_⟩
    intro u xu yu
    obtain ⟨w, xw, yw, wz, wu⟩ := ip x y z u hz'.1 hz'.2 xu yu
    exact le_trans (hz.2 (show w ∈ T from ⟨xw,yw⟩) wz) wu
  have lub (s : Set A) : ∃ z, IsLUB s z := by
    let T := lowerBounds (upperBounds s)
    have chain (c : Set A) (hc : c ⊆ T) (ht : IsChain (· ≤ ·) c) :
        ∃ z ∈ T, ∀ w ∈ c, w ≤ z := by
      obtain ⟨z, hz⟩ := up c ht
      exact ⟨z, fun _ hu => hz.2 (fun _ hw => hc hw hu), hz.1⟩
    obtain ⟨z, hz⟩ := zorn_le₀ T chain
    refine ⟨z, ?_, hz.1⟩
    intro x hx
    obtain ⟨w, zw, xw, h⟩ := two z x
    have hw : w ∈ T := fun u hu => h u (hz.1 hu) (hu hx)
    exact xw.trans (hz.2 hw zw)
  choose top good using lub
  let : SupSet A := ⟨top⟩
  exact ⟨completeLatticeOfSup A good, fun _ _ => Iff.rfl⟩

end

theorem complete
    (ip : ∀ x y u v : Biclosed M, x ≤ u → y ≤ u → x ≤ v → y ≤ v →
      ∃ z, x ≤ z ∧ y ≤ z ∧ z ≤ u ∧ z ≤ v) :
    ∃ L : CompleteLattice (Biclosed M), ∀ x y, L.le x y ↔ x ≤ y := by
  have up (c : Set (Biclosed M)) (h : IsChain (· ≤ ·) c) : ∃ z, IsLUB c z := by
    obtain ⟨z,g,_⟩ := chain_up c h
    exact ⟨z,g⟩
  have down (c : Set (Biclosed M)) (h : IsChain (· ≥ ·) c) : ∃ z, IsGLB c z := by
    obtain ⟨z,g,_⟩ := chain_down c h
    exact ⟨z,g⟩
  exact complete_of_interpolation up down ip

end Atom224

theorem OMA.solution : OMA.R_arxiv_2502_05875_R1_H2_R2.H4 := by
  intro T _ D
  by_cases ok : ∃ L : CompleteLattice (Biclosed D), (∀ a b, L.le a b ↔ a.val ⊆ b.val) ∧
      @IsSemidistributive _ L.toLattice ∧ @HasSeparatingFiniteQuotients _ L
  · exact Or.inl ok
  have big : 3 ≤ Nat.card T := by
    by_contra! h
    exact ok (RankTwoBiclosed222.rank_le_two_biclosed_finite T (by omega) D)
  refine Or.inr ⟨big,?_⟩
  intro grow
  let _ : Fintype T := Fintype.ofFinite T
  have ip := Atom224.interpolate (M := D) grow
  refine ⟨ip,?_⟩
  by_contra no
  obtain ⟨L,ord⟩ := Atom224.complete ip
  have steps : RootWall222.SimpleSteps D := by
    intro i a b ha hb h v hv ne
    by_contra nv
    exact no ⟨i,a,b,v,h,ha,hb,hv,nv,ne⟩
  exact ok ⟨L,ord,RootWall222.consequences (RootWall222.finite_away D) steps L ord⟩
