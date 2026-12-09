import OMAStatements.S_mo_181577

/-!
# Proof of MathOverflow 181577 (Q3)

We establish both expected-value identities for `[n, k + 1]` Reed-Solomon codes over a finite
field `F` by double counting pairs `(r, c)` with `c ∈ RS n k α` and `hammingDist c r ≤ e`
(respectively `= e`), counting `|RS n k α| = |F|^(k + 1)` via polynomial interpolation and root
bounds (`k + 1 ≤ n`), and counting the Hamming sphere of radius `i` via its coordinate support.
-/

namespace OMA.P_mo_181577

open scoped BigOperators

section Helpers

private noncomputable def polyOf {F : Type} [Field F] (k : ℕ) (coeff : Fin (k + 1) → F) :
    Polynomial F :=
  ∑ j : Fin (k + 1), Polynomial.C (coeff j) * Polynomial.X ^ (j : ℕ)

private noncomputable def rsEval {F : Type} [Field F] (n k : ℕ) (α : Fin n → F)
    (coeff : Fin (k + 1) → F) : Fin n → F :=
  fun i => (polyOf k coeff).eval (α i)

private lemma polyOf_degree_lt {F : Type} [Field F] (k : ℕ) (coeff : Fin (k + 1) → F) :
    (polyOf k coeff).degree < ((k + 1 : ℕ) : WithBot ℕ) := by
  have hle : (polyOf k coeff).degree ≤ ((k : ℕ) : WithBot ℕ) := by
    refine (Polynomial.degree_sum_le _ _).trans ?_
    refine Finset.sup_le fun j _ => ?_
    refine (Polynomial.degree_C_mul_X_pow_le (j : ℕ) (coeff j)).trans ?_
    exact Nat.cast_le.mpr (Nat.le_of_lt_succ j.isLt)
  exact lt_of_le_of_lt hle (Nat.cast_lt.mpr (Nat.lt_succ_self k))

private lemma polyOf_coeff {F : Type} [Field F] (k : ℕ) (coeff : Fin (k + 1) → F) (m : ℕ) :
    (polyOf k coeff).coeff m = if hm : m < k + 1 then coeff ⟨m, hm⟩ else 0 := by
  have hsum : (polyOf k coeff).coeff m =
      ∑ j : Fin (k + 1), (Polynomial.C (coeff j) * Polynomial.X ^ (j : ℕ)).coeff m := by
    change (Polynomial.lcoeff F m) (polyOf k coeff) = _
    rw [polyOf, map_sum]
    rfl
  have hsum2 : (∑ j : Fin (k + 1), (Polynomial.C (coeff j) * Polynomial.X ^ (j : ℕ)).coeff m) =
      ∑ j : Fin (k + 1), if m = (j : ℕ) then coeff j else 0 :=
    Finset.sum_congr rfl fun j _ => by simp only [Polynomial.coeff_C_mul_X_pow]
  rw [hsum, hsum2]
  by_cases hm : m < k + 1
  · rw [dif_pos hm, Finset.sum_eq_single (⟨m, hm⟩ : Fin (k + 1))]
    · simp
    · intro j _ hj
      have hne : m ≠ (j : ℕ) := fun h => hj (Fin.ext h.symm)
      simp [hne]
    · simp
  · rw [dif_neg hm]
    refine Finset.sum_eq_zero fun j _ => ?_
    have hne : m ≠ (j : ℕ) := (Nat.ne_of_lt (lt_of_lt_of_le j.isLt (Nat.le_of_not_lt hm))).symm
    simp [hne]

private lemma rsEval_injective {F : Type} [Field F] [DecidableEq F]
    (n k : ℕ) (α : Fin n → F) (hα : Function.Injective α) (hkn : k + 1 ≤ n) :
    Function.Injective (rsEval n k α) := by
  intro coeff₁ coeff₂ h_eq
  let p : Polynomial F := polyOf k (fun j => coeff₁ j - coeff₂ j)
  have hp_deg : p.degree < ((k + 1 : ℕ) : WithBot ℕ) := polyOf_degree_lt k _
  have hp_eval : ∀ i : Fin n, p.eval (α i) = 0 := by
    intro i
    have hi := congrFun h_eq i
    simp only [p, rsEval, polyOf, Polynomial.eval_finsetSum, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X, sub_mul] at hi ⊢
    rw [Finset.sum_sub_distrib, sub_eq_zero]
    exact hi
  have hp_zero : p = 0 := by
    by_contra hpne
    have hsub : Finset.univ.image α ⊆ p.roots.toFinset := by
      intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hpne).mpr (hp_eval i))
    have hcard_le : n ≤ p.natDegree := by
      calc
        n = (Finset.univ : Finset (Fin n)).card := (Fintype.card_fin n).symm
        _ = (Finset.univ.image α).card :=
            (Finset.card_image_of_injective Finset.univ hα).symm
        _ ≤ p.roots.toFinset.card := Finset.card_le_card hsub
        _ ≤ Multiset.card p.roots := Multiset.toFinset_card_le _
        _ ≤ p.natDegree := Polynomial.card_roots' p
    have hnat_lt : p.natDegree < k + 1 :=
      (Polynomial.natDegree_lt_iff_degree_lt hpne).mpr hp_deg
    omega
  funext j
  have hcj : p.coeff (j : ℕ) = 0 := by rw [hp_zero, Polynomial.coeff_zero]
  rw [polyOf_coeff, dif_pos j.isLt] at hcj
  exact sub_eq_zero.mp hcj

private noncomputable def rsFinset {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (α : Fin n → F) : Finset (Fin n → F) :=
  Finset.univ.image (rsEval n k α)

private lemma mem_rsFinset {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (α : Fin n → F) (c : Fin n → F) :
    c ∈ rsFinset n k α ↔ c ∈ OMA.S_mo_181577.RS n k α := by
  simp only [rsFinset, Finset.mem_image, Finset.mem_univ, true_and,
    OMA.S_mo_181577.RS, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨coeff, rfl⟩
    exact ⟨polyOf k coeff, polyOf_degree_lt k coeff, fun _ => rfl⟩
  · rintro ⟨p, hp_deg, hp_eval⟩
    refine ⟨fun j => p.coeff (j : ℕ), ?_⟩
    ext i
    have hp_eq : polyOf k (fun j => p.coeff (j : ℕ)) = p := by
      ext m
      rw [polyOf_coeff]
      split_ifs with hm
      · rfl
      · symm
        refine Polynomial.coeff_eq_zero_of_degree_lt ?_
        exact lt_of_lt_of_le hp_deg (Nat.cast_le.mpr (by omega))
    simp only [rsEval, hp_eq, hp_eval]

private lemma card_rsFinset {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (α : Fin n → F) (hα : Function.Injective α) (hkn : k + 1 ≤ n) :
    (rsFinset n k α).card = Fintype.card F ^ (k + 1) := by
  rw [rsFinset, Finset.card_image_of_injective _ (rsEval_injective n k α hα hkn),
    Finset.card_univ, Fintype.card_fun, Fintype.card_fin]

private lemma double_count_rs {F : Type} [Field F] [Fintype F] [DecidableEq F]
    (n k : ℕ) (α : Fin n → F)
    (P : (Fin n → F) → (Fin n → F) → Prop) [∀ c r, Decidable (P c r)] :
    (∑ r : Fin n → F, (Set.ncard {c : Fin n → F | c ∈ OMA.S_mo_181577.RS n k α ∧ P c r} : ℚ)) =
      ∑ c ∈ rsFinset n k α,
        ((Finset.univ.filter fun r : Fin n → F => P c r).card : ℚ) := by
  have hnat :
      (∑ r : Fin n → F, Set.ncard {c : Fin n → F | c ∈ OMA.S_mo_181577.RS n k α ∧ P c r}) =
        ∑ c ∈ rsFinset n k α,
          (Finset.univ.filter fun r : Fin n → F => P c r).card := by
    have hcard : ∀ r : Fin n → F,
        Set.ncard {c : Fin n → F | c ∈ OMA.S_mo_181577.RS n k α ∧ P c r} =
          ((rsFinset n k α).filter fun c => P c r).card := by
      intro r
      have hset : {c : Fin n → F | c ∈ OMA.S_mo_181577.RS n k α ∧ P c r} =
          (((rsFinset n k α).filter fun c => P c r : Finset (Fin n → F)) : Set (Fin n → F)) := by
        ext c
        simp [mem_rsFinset]
      rw [hset, Set.ncard_coe_finset]
    simp_rw [hcard]
    calc
      (∑ r : Fin n → F, ((rsFinset n k α).filter fun c => P c r).card)
          = ∑ r : Fin n → F, ∑ c ∈ rsFinset n k α,
              if P c r then 1 else 0 := by
            refine Finset.sum_congr rfl fun r _ => ?_
            rw [Finset.card_filter]
      _ = ∑ c ∈ rsFinset n k α, ∑ r : Fin n → F,
            if P c r then 1 else 0 := Finset.sum_comm
      _ = ∑ c ∈ rsFinset n k α,
            (Finset.univ.filter fun r : Fin n → F => P c r).card := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.card_filter]
  exact_mod_cast hnat

private lemma card_hamming_sphere {F : Type} [Fintype F] [DecidableEq F]
    (n i : ℕ) (c : Fin n → F) :
    (Finset.univ.filter fun r : Fin n → F => hammingDist c r = i).card =
      n.choose i * (Fintype.card F - 1) ^ i := by
  let supp : (Fin n → F) → Finset (Fin n) := fun r => Finset.univ.filter fun j => c j ≠ r j
  have hham : ∀ r : Fin n → F, hammingDist c r = (supp r).card := fun _ => rfl
  simp_rw [hham]
  let S : Finset (Finset (Fin n)) := (Finset.univ : Finset (Fin n)).powersetCard i
  have hpart : (Finset.univ.filter fun r : Fin n → F => (supp r).card = i) =
      S.biUnion (fun s => Finset.univ.filter fun r : Fin n → F => supp r = s) := by
    ext r
    simp [S, Finset.mem_biUnion, Finset.mem_powersetCard, Finset.subset_univ]
  rw [hpart, Finset.card_biUnion]
  · have hfiber : ∀ s ∈ S,
        (Finset.univ.filter fun r : Fin n → F => supp r = s).card = (Fintype.card F - 1) ^ i := by
      intro s hs
      have hscard : s.card = i := (Finset.mem_powersetCard.mp hs).2
      let e : {r : Fin n → F // supp r = s} ≃ ((j : s) → {y : F // y ≠ c j}) :=
        { toFun := fun r j => ⟨r.1 j.1, by
            have hj : j.1 ∈ supp r.1 := by rw [r.2]; exact j.2
            exact ((Finset.mem_filter.mp hj).2).symm⟩
          invFun := fun f => ⟨fun j => if hj : j ∈ s then (f ⟨j, hj⟩).1 else c j, by
            ext j
            simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and]
            by_cases hj : j ∈ s
            · simp [hj, (f ⟨j, hj⟩).2.symm]
            · simp [hj]⟩
          left_inv := fun r => by
            ext j
            by_cases hj : j ∈ s
            · simp [hj]
            · have hnot : j ∉ supp r.1 := by rw [r.2]; exact hj
              simp only [supp, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hnot
              simp [hj, hnot]
          right_inv := fun f => by
            ext j
            simp [j.2] }
      have hcard_sub : (Finset.univ.filter fun r : Fin n → F => supp r = s).card =
          Fintype.card {r : Fin n → F // supp r = s} := by
        rw [Fintype.card_subtype]
      rw [hcard_sub, Fintype.card_congr e, Fintype.card_pi]
      have hne : ∀ j : s, Fintype.card {y : F // y ≠ c j.1} = Fintype.card F - 1 := by
        intro j
        rw [Fintype.card_subtype]
        have hfeq : Finset.univ.filter (fun y : F => y ≠ c j.1) = Finset.univ.erase (c j.1) := by
          ext y
          simp [Finset.mem_erase]
        rw [hfeq, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
      simp_rw [hne]
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_coe, hscard]
    rw [Finset.sum_congr rfl hfiber, Finset.sum_const, nsmul_eq_mul]
    simp [S, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  · intro s₁ _ s₂ _ hne
    exact Finset.disjoint_filter.mpr fun r _ h1 h2 => hne (h1.symm.trans h2)

private lemma card_hamming_ball {F : Type} [Fintype F] [DecidableEq F]
    (n e : ℕ) (c : Fin n → F) :
    (Finset.univ.filter fun r : Fin n → F => hammingDist c r ≤ e).card =
      ∑ i ∈ Finset.range (e + 1), n.choose i * (Fintype.card F - 1) ^ i := by
  have hpart : (Finset.univ.filter fun r : Fin n → F => hammingDist c r ≤ e) =
      (Finset.range (e + 1)).biUnion
        (fun i => Finset.univ.filter fun r : Fin n → F => hammingDist c r = i) := by
    ext r
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion, Finset.mem_range]
    constructor
    · intro hle
      exact ⟨hammingDist c r, Nat.lt_succ_of_le hle, rfl⟩
    · rintro ⟨i, hi, rfl⟩
      exact Nat.le_of_lt_succ hi
  rw [hpart, Finset.card_biUnion]
  · refine Finset.sum_congr rfl fun i _ => card_hamming_sphere n i c
  · intro i₁ _ i₂ _ hne
    exact Finset.disjoint_filter.mpr fun r _ h1 h2 => hne (h1.symm.trans h2)

end Helpers

end OMA.P_mo_181577

theorem OMA.solution : type_of% @OMA.S_mo_181577.main := by
  intro F _ _ _ n k e α hα hkn
  have hpos : 0 < Fintype.card F := Fintype.card_pos
  have hcast_sub : ((Fintype.card F - 1 : ℕ) : ℚ) = (Fintype.card F : ℚ) - 1 := by
    rw [Nat.cast_sub hpos, Nat.cast_one]
  refine ⟨?_, ?_⟩
  · rw [OMA.P_mo_181577.double_count_rs n k α (fun c r => hammingDist c r ≤ e)]
    have hterm : ∀ c ∈ OMA.P_mo_181577.rsFinset n k α,
        ((Finset.univ.filter fun r : Fin n → F => hammingDist c r ≤ e).card : ℚ) =
          ∑ i ∈ Finset.range (e + 1),
            (n.choose i : ℚ) * ((Fintype.card F : ℚ) - 1) ^ i := by
      intro c _
      rw [OMA.P_mo_181577.card_hamming_ball]
      push_cast [hcast_sub]
      rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      OMA.P_mo_181577.card_rsFinset n k α hα hkn]
    push_cast
    rfl
  · rw [OMA.P_mo_181577.double_count_rs n k α (fun c r => hammingDist c r = e)]
    have hterm : ∀ c ∈ OMA.P_mo_181577.rsFinset n k α,
        ((Finset.univ.filter fun r : Fin n → F => hammingDist c r = e).card : ℚ) =
          (n.choose e : ℚ) * ((Fintype.card F : ℚ) - 1) ^ e := by
      intro c _
      rw [OMA.P_mo_181577.card_hamming_sphere]
      push_cast [hcast_sub]
      rfl
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, nsmul_eq_mul,
      OMA.P_mo_181577.card_rsFinset n k α hα hkn]
    push_cast
    rfl
