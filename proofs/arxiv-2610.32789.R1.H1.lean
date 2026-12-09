import OMAReductions.R_arxiv_2610_32789_R1

-- Adapted from the Apache-2.0 open batch PR #187120 by pmaster.

/-!
# Proof of `arxiv-2610.32789.R1.H1`: even-distance upper bound `T_q(n, 2h) = O(q^n / n^h)`

Proves Proposition 1.2 of Csajbok, Mukkamala, and Nagy (arXiv:2610.32789) unconditionally:
1. `frankl_katona`: Frankl-Katona (1979) intersection theorem via strong induction and Lubell sum.
2. `sunflower_bound_balanced`: Bradac-Bucic-Sudakov (2023) recipe/closure bound showing any
   `(2t+1)`-uniform family on `Fin n` without a 3-sunflower of kernel size `t` has cardinality
   at most `C_sun t * n ^ t`.
3. `T_two_bound`: Bassalygo layer transfer at weight `2h - 1` on `Fin n → Fin 2`.
4. `alphabet_restriction`: coordinatewise distinct-pair averaging `2^n * T q n r ≤ q^n * T 2 n r`.
-/

namespace OMA.P_arxiv_2610_32789_R1_H1

open OMA.S_arxiv_2610_32789 Asymptotics Filter
open scoped Classical

private lemma card_sdiff_of_sub {α : Type*} [DecidableEq α] {A B : Finset α} (h : A ⊆ B) :
    (B \ A).card = B.card - A.card := by
  rw [Finset.card_sdiff, Finset.inter_eq_left.mpr h]

private lemma univ_image_orderEmbOfFin {n k : ℕ} (e : Finset (Fin n)) (h : e.card = k) :
    Finset.univ.image (e.orderEmbOfFin h) = e := by
  rw [← Finset.coe_inj, Finset.coe_image, Finset.coe_univ, Set.image_univ,
    Finset.range_orderEmbOfFin]

private lemma frankl_katona {α : Type*} [DecidableEq α] (m : ℕ) (X : Finset α) (hX : X.card = m)
    (D : Fin (m + 1) → Finset α) (hDX : ∀ i, D i ⊆ X) :
    ∃ K : Finset (Fin (m + 1)), K.Nonempty ∧
      (X.filter (fun x => ∀ i ∈ K, x ∈ D i)).card = K.card - 1 := by
  revert X hX D hDX
  refine Nat.strongRecOn m fun m ih X hX D hDX => ?_
  by_contra hno
  have hno' : ∀ K : Finset (Fin (m + 1)), K.Nonempty →
      (X.filter (fun x => ∀ i ∈ K, x ∈ D i)).card ≠ K.card - 1 :=
    fun K hK hEq => hno ⟨K, hK, hEq⟩
  have hpos : ∀ i : Fin (m + 1), 1 ≤ (D i).card := by
    intro i
    have h1 := hno' {i} (Finset.singleton_nonempty i)
    have hfilt : X.filter (fun x => ∀ j ∈ ({i} : Finset (Fin (m + 1))), x ∈ D j) = D i := by
      ext x
      simp only [Finset.mem_filter, Finset.mem_singleton, forall_eq, and_iff_right_iff_imp]
      exact fun hx => hDX i hx
    rw [hfilt, Finset.card_singleton] at h1
    omega
  let deg : α → ℕ := fun x => (Finset.univ.filter (fun j : Fin (m + 1) => x ∈ D j)).card
  have hdeg_le : ∀ (i : Fin (m + 1)) (x : α), x ∈ D i → deg x ≤ (D i).card := by
    intro i x hx
    by_contra hnotle
    have hgt : (D i).card < deg x := Nat.lt_of_not_ge hnotle
    let Jall : Finset (Fin (m + 1)) :=
      (Finset.univ.filter (fun j : Fin (m + 1) => x ∈ D j)).erase i
    have hi_mem : i ∈ Finset.univ.filter (fun j : Fin (m + 1) => x ∈ D j) :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩
    have hJall_card : Jall.card = deg x - 1 := Finset.card_erase_of_mem hi_mem
    let X' : Finset α := (D i).erase x
    let m' : ℕ := X'.card
    have hpos_i : 1 ≤ (D i).card := hpos i
    have hm'_eq : m' = (D i).card - 1 := Finset.card_erase_of_mem hx
    have hDi_le : (D i).card ≤ m := hX ▸ Finset.card_le_card (hDX i)
    have hm'_lt : m' < m := by omega
    have hm'_le_Jall : m' + 1 ≤ Jall.card := by omega
    obtain ⟨J0, hJ0_sub, hJ0_card⟩ := Finset.exists_subset_card_eq hm'_le_Jall
    let emb := J0.orderEmbOfFin hJ0_card
    let D' : Fin (m' + 1) → Finset α := fun r => (D (emb r) ∩ D i).erase x
    have hD'X' : ∀ r : Fin (m' + 1), D' r ⊆ X' := by
      intro r y hy
      rcases Finset.mem_erase.mp hy with ⟨hyne, hyint⟩
      exact Finset.mem_erase.mpr ⟨hyne, (Finset.mem_inter.mp hyint).2⟩
    obtain ⟨K0, hK0_ne, hK0_eq⟩ := ih m' hm'_lt X' rfl D' hD'X'
    let K' : Finset (Fin (m + 1)) := K0.map emb.toEmbedding
    have hi_not_K' : i ∉ K' := by
      intro hiK'
      rcases Finset.mem_map.mp hiK' with ⟨r, _, hr_eq⟩
      have hmemJ0 : emb r ∈ J0 := Finset.orderEmbOfFin_mem J0 hJ0_card r
      have hmemJall : i ∈ Jall := hr_eq ▸ hJ0_sub hmemJ0
      exact (Finset.mem_erase.mp hmemJall).1 rfl
    let K : Finset (Fin (m + 1)) := insert i K'
    have hK_ne : K.Nonempty := Finset.insert_nonempty i K'
    have hK_card : K.card = K0.card + 1 := by
      rw [Finset.card_insert_eq_ite, if_neg hi_not_K', Finset.card_map]
    let SK : Finset α := X.filter (fun y => ∀ k ∈ K, y ∈ D k)
    have hx_SK : x ∈ SK := by
      refine Finset.mem_filter.mpr ⟨hDX i hx, fun k hk => ?_⟩
      rcases Finset.mem_insert.mp hk with rfl | hk'
      · exact hx
      · rcases Finset.mem_map.mp hk' with ⟨r, _, rfl⟩
        have hmemJall : emb r ∈ Jall := hJ0_sub (Finset.orderEmbOfFin_mem J0 hJ0_card r)
        exact (Finset.mem_filter.mp (Finset.mem_erase.mp hmemJall).2).2
    have hSK_erase : SK.erase x = X'.filter (fun y => ∀ r ∈ K0, y ∈ D' r) := by
      ext y
      simp only [SK, K, K', X', D', Finset.mem_erase, Finset.mem_filter, Finset.mem_insert,
        Finset.mem_map, RelEmbedding.coe_toEmbedding, Finset.mem_inter]
      constructor
      · rintro ⟨hyx, _, hall⟩
        refine ⟨⟨hyx, hall i (Or.inl rfl)⟩, fun r hr => ⟨hyx, ?_, hall i (Or.inl rfl)⟩⟩
        exact hall (emb r) (Or.inr ⟨r, hr, rfl⟩)
      · rintro ⟨⟨hyx, hyDi⟩, hall⟩
        refine ⟨hyx, hDX i hyDi, fun k hk => ?_⟩
        rcases hk with rfl | ⟨r, hr, rfl⟩
        · exact hyDi
        · exact (hall r hr).2.1
    have hSK_card : SK.card = K.card - 1 := by
      have h1 : (SK.erase x).card = SK.card - 1 := Finset.card_erase_of_mem hx_SK
      have hSK_pos : 1 ≤ SK.card := Finset.card_pos.mpr ⟨x, hx_SK⟩
      have hK0_pos : 1 ≤ K0.card := Finset.card_pos.mpr hK0_ne
      rw [hSK_erase] at h1
      omega
    exact hno' K hK_ne hSK_card
  have hsum_lhs :
      (∑ i : Fin (m + 1), ∑ x ∈ D i, ((D i).card : ℚ)⁻¹) = (m : ℚ) + 1 := by
    have hterm : ∀ i : Fin (m + 1), (∑ _x ∈ D i, ((D i).card : ℚ)⁻¹) = 1 := by
      intro i
      have hpos_i : 1 ≤ (D i).card := hpos i
      rw [Finset.sum_const, nsmul_eq_mul]
      have hne : ((D i).card : ℚ) ≠ 0 := by exact_mod_cast (by omega : (D i).card ≠ 0)
      exact mul_inv_cancel₀ hne
    simp only [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one,
      Nat.cast_add, Nat.cast_one]
  have hsum_le :
      (∑ i : Fin (m + 1), ∑ x ∈ D i, ((D i).card : ℚ)⁻¹) ≤
        ∑ i : Fin (m + 1), ∑ x ∈ D i, (deg x : ℚ)⁻¹ := by
    refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun x hx => ?_
    have hdeg_pos : (0 : ℚ) < (deg x : ℚ) := by
      have hx_mem : i ∈ Finset.univ.filter (fun j : Fin (m + 1) => x ∈ D j) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ i, hx⟩
      have h1 : 1 ≤ deg x := Finset.card_pos.mpr ⟨i, hx_mem⟩
      exact_mod_cast h1
    exact inv_anti₀ hdeg_pos (by exact_mod_cast hdeg_le i x hx)
  have hsum_swap :
      (∑ i : Fin (m + 1), ∑ x ∈ D i, (deg x : ℚ)⁻¹) =
        ∑ x ∈ X, (deg x : ℚ) * (deg x : ℚ)⁻¹ := by
    have hrewrite : ∀ i : Fin (m + 1),
        (∑ x ∈ D i, (deg x : ℚ)⁻¹) = ∑ x ∈ X, if x ∈ D i then (deg x : ℚ)⁻¹ else 0 := by
      intro i
      have hDi_eq : D i = X.filter (fun x => x ∈ D i) := by
        ext x
        rw [Finset.mem_filter]
        exact ⟨fun hx => ⟨hDX i hx, hx⟩, fun h => h.2⟩
      conv_lhs => rw [hDi_eq]
      rw [Finset.sum_filter]
    simp_rw [hrewrite]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun x _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsum_rhs : (∑ x ∈ X, (deg x : ℚ) * (deg x : ℚ)⁻¹) ≤ (m : ℚ) := by
    calc ∑ x ∈ X, (deg x : ℚ) * (deg x : ℚ)⁻¹
        ≤ ∑ _x ∈ X, (1 : ℚ) := by
          refine Finset.sum_le_sum fun x _ => ?_
          by_cases hd : deg x = 0
          · simp [hd]
          · have hne : (deg x : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
            rw [mul_inv_cancel₀ hne]
      _ = (m : ℚ) := by simp [hX]
  linarith

private abbrev SubT (t : ℕ) := { I : Finset (Fin (2 * t + 1)) // I.card = t }

private def IsClosed {t : ℕ} (f : SubT t → Fin (2 * t + 1)) (C : Finset (Fin (2 * t + 1))) : Prop :=
  ∀ I : SubT t, I.1 ⊆ C → f I ∈ C

private inductive Reachable {t : ℕ} (f : SubT t → Fin (2 * t + 1)) :
    Finset (Fin (2 * t + 1)) → Prop
  | base (J : SubT t) : Reachable f J.1
  | step {C : Finset (Fin (2 * t + 1))} (hC : Reachable f C) (I : SubT t)
      (hIC : I.1 ⊆ C) (hmem : f I ∉ C) : Reachable f (insert (f I) C)

private lemma exists_closed_reachable {t : ℕ} (f : SubT t → Fin (2 * t + 1)) (J : SubT t) :
    ∃ C : Finset (Fin (2 * t + 1)), J.1 ⊆ C ∧ Reachable f C ∧ IsClosed f C := by
  let R : Finset (Finset (Fin (2 * t + 1))) :=
    Finset.univ.filter (fun C => J.1 ⊆ C ∧ Reachable f C)
  have hJ_mem : J.1 ∈ R :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.Subset.refl _, Reachable.base J⟩
  obtain ⟨C, hCR, hCmax⟩ := Finset.exists_max_image R Finset.card ⟨J.1, hJ_mem⟩
  rcases Finset.mem_filter.mp hCR with ⟨_, hJC, hReach⟩
  refine ⟨C, hJC, hReach, fun I hIC => ?_⟩
  by_contra hnot
  let C' := insert (f I) C
  have hC'R : C' ∈ R := Finset.mem_filter.mpr
    ⟨Finset.mem_univ _, Finset.Subset.trans hJC (Finset.subset_insert _ _),
      Reachable.step hReach I hIC hnot⟩
  have hle := hCmax C' hC'R
  have hcard : C'.card = C.card + 1 := by
    rw [Finset.card_insert_eq_ite, if_neg hnot]
  omega

private lemma reachable_univ {t : ℕ} (f : SubT t → Fin (2 * t + 1))
    (hf : ∀ I : SubT t, f I ∉ I.1) : Reachable f Finset.univ := by
  by_contra hnot_univ
  let Good : Finset (Fin (2 * t + 1)) → Prop := fun C => C ≠ Finset.univ ∧ IsClosed f C
  have hGood_cover : ∀ J : SubT t, ∃ C, Good C ∧ J.1 ⊆ C := by
    intro J
    obtain ⟨C, hJC, hReach, hCl⟩ := exists_closed_reachable f J
    refine ⟨C, ⟨fun hEq => hnot_univ (hEq ▸ hReach), hCl⟩, hJC⟩
  have hGood_card_ne : ∀ C, Good C → C.card ≠ t := by
    intro C ⟨_, hCl⟩ hcard
    exact hf ⟨C, hcard⟩ (hCl ⟨C, hcard⟩ (Finset.Subset.refl _))
  let Uncov : Finset (Finset (Fin (2 * t + 1))) :=
    Finset.univ.filter (fun S => ∀ C, Good C → ¬ S ⊆ C)
  have huniv_uncov : (Finset.univ : Finset (Fin (2 * t + 1))) ∈ Uncov := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun C ⟨hne, _⟩ hsub => ?_⟩
    exact hne (Finset.eq_univ_of_forall fun x => hsub (Finset.mem_univ x))
  obtain ⟨S, hSUncov, hSmin⟩ :=
    Finset.exists_min_image Uncov Finset.card ⟨Finset.univ, huniv_uncov⟩
  have hS_not_cov : ∀ C, Good C → ¬ S ⊆ C := (Finset.mem_filter.mp hSUncov).2
  have hS_ge : t + 1 ≤ S.card := by
    by_contra hnotle
    have hlt : S.card < t + 1 := Nat.lt_of_not_ge hnotle
    have hrem : t - S.card ≤ (Finset.univ \ S).card := by
      rw [card_sdiff_of_sub (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨T, hT_sub, hT_card⟩ := Finset.exists_subset_card_eq hrem
    let Jset := S ∪ T
    have hdisj : Disjoint S T :=
      Finset.disjoint_left.mpr fun x hxS hxT => (Finset.mem_sdiff.mp (hT_sub hxT)).2 hxS
    have hJcard : Jset.card = t := by
      rw [Finset.card_union_of_disjoint hdisj, hT_card]
      omega
    obtain ⟨C, hGoodC, hJC⟩ := hGood_cover ⟨Jset, hJcard⟩
    exact hS_not_cov C hGoodC (Finset.Subset.trans Finset.subset_union_left hJC)
  obtain ⟨S0, hS0_sub, hS0_card⟩ := Finset.exists_subset_card_eq hS_ge
  let e0 := S0.orderEmbOfFin hS0_card
  have hex_A : ∀ r : Fin (t + 1), ∃ C, Good C ∧ S.erase (e0 r) ⊆ C := by
    intro r
    by_contra hnoC
    have hnoC' : ∀ C, Good C → ¬ S.erase (e0 r) ⊆ C :=
      fun C hGC hsub => hnoC ⟨C, hGC, hsub⟩
    have hmemS : e0 r ∈ S := hS0_sub (Finset.orderEmbOfFin_mem S0 hS0_card r)
    have herase_uncov : S.erase (e0 r) ∈ Uncov :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hnoC'⟩
    have hle := hSmin (S.erase (e0 r)) herase_uncov
    have hcard_er : (S.erase (e0 r)).card = S.card - 1 := Finset.card_erase_of_mem hmemS
    omega
  let A : Fin (t + 1) → Finset (Fin (2 * t + 1)) := fun r => (hex_A r).choose
  have hA_good : ∀ r : Fin (t + 1), Good (A r) := fun r => (hex_A r).choose_spec.1
  have hA_sub : ∀ r : Fin (t + 1), S.erase (e0 r) ⊆ A r := fun r => (hex_A r).choose_spec.2
  have hA_not_mem : ∀ r : Fin (t + 1), e0 r ∉ A r := by
    intro r hmemA
    apply hS_not_cov (A r) (hA_good r)
    intro x hxS
    by_cases hxe : x = e0 r
    · exact hxe ▸ hmemA
    · exact hA_sub r (Finset.mem_erase.mpr ⟨hxe, hxS⟩)
  let X : Finset (Fin (2 * t + 1)) := Finset.univ \ S0
  have hX_card : X.card = t := by
    rw [card_sdiff_of_sub (Finset.subset_univ S0), Finset.card_univ, Fintype.card_fin, hS0_card]
    omega
  let D : Fin (t + 1) → Finset (Fin (2 * t + 1)) := fun r => A r \ S0
  have hDX : ∀ r : Fin (t + 1), D r ⊆ X :=
    fun r _ hy => Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, (Finset.mem_sdiff.mp hy).2⟩
  obtain ⟨K, hK_ne, hK_eq⟩ := frankl_katona t X hX_card D hDX
  let Aint : Finset (Fin (2 * t + 1)) := Finset.univ.filter (fun y => ∀ r ∈ K, y ∈ A r)
  have hAint_good : Good Aint := by
    refine ⟨?_, ?_⟩
    · intro hEq
      rcases hK_ne with ⟨r0, hr0⟩
      apply (hA_good r0).1
      refine Finset.eq_univ_of_forall fun y => ?_
      have hy : y ∈ Aint := hEq ▸ Finset.mem_univ y
      exact (Finset.mem_filter.mp hy).2 r0 hr0
    · intro I hIAint
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, fun r hr => ?_⟩
      exact (hA_good r).2 I (fun y hy => (Finset.mem_filter.mp (hIAint hy)).2 r hr)
  have hAint_inter : Aint ∩ S0 = S0 \ K.map e0.toEmbedding := by
    ext y
    simp only [Aint, Finset.mem_inter, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_sdiff, Finset.mem_map, RelEmbedding.coe_toEmbedding]
    constructor
    · rintro ⟨hyA, hyS0⟩
      refine ⟨hyS0, ?_⟩
      rintro ⟨r, hrK, rfl⟩
      exact hA_not_mem r (hyA r hrK)
    · rintro ⟨hyS0, hnotK⟩
      refine ⟨fun r hrK => ?_, hyS0⟩
      have hy_ne : y ≠ e0 r := fun hEq => hnotK ⟨r, hrK, hEq.symm⟩
      exact hA_sub r (Finset.mem_erase.mpr ⟨hy_ne, hS0_sub hyS0⟩)
  have hAint_sdiff : Aint \ S0 = X.filter (fun y => ∀ r ∈ K, y ∈ D r) := by
    ext y
    simp only [Aint, X, D, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨hyA, hyS0⟩
      exact ⟨hyS0, fun r hr => ⟨hyA r hr, hyS0⟩⟩
    · rintro ⟨hyS0, hyD⟩
      exact ⟨fun r hr => (hyD r hr).1, hyS0⟩
  have hKmap_sub : K.map e0.toEmbedding ⊆ S0 := by
    intro y hy
    rcases Finset.mem_map.mp hy with ⟨r, _, rfl⟩
    exact Finset.orderEmbOfFin_mem S0 hS0_card r
  have hAint_card : Aint.card = t := by
    have hsplit : (Aint ∩ S0).card + (Aint \ S0).card = Aint.card :=
      Finset.card_inter_add_card_sdiff Aint S0
    have h1 : (Aint ∩ S0).card = (t + 1) - K.card := by
      rw [hAint_inter, card_sdiff_of_sub hKmap_sub, hS0_card, Finset.card_map]
    have h2 : (Aint \ S0).card = K.card - 1 := by
      rw [hAint_sdiff, hK_eq]
    have hK_pos : 1 ≤ K.card := Finset.card_pos.mpr hK_ne
    have hK_le : K.card ≤ t + 1 := by
      calc K.card ≤ Fintype.card (Fin (t + 1)) := Finset.card_le_univ K
        _ = t + 1 := Fintype.card_fin (t + 1)
    omega
  exact hGood_card_ne Aint hAint_good hAint_card

private def C_sun (t : ℕ) : ℕ :=
  (2 * t + 1) ^ Nat.choose (2 * t + 1) t * (2 * (t + 1)) ^ (t + 1)

private lemma exists_link_cover {t n : ℕ} (H : Finset (Finset (Fin n)))
    (hUnif : ∀ e ∈ H, e.card = 2 * t + 1)
    (hNoSun : ¬ ∃ (e1 e2 e3 S : Finset (Fin n)),
      e1 ∈ H ∧ e2 ∈ H ∧ e3 ∈ H ∧ S.card = t ∧ S ⊆ e1 ∧ S ⊆ e2 ∧ S ⊆ e3 ∧
      Disjoint (e1 \ S) (e2 \ S) ∧ Disjoint (e1 \ S) (e3 \ S) ∧ Disjoint (e2 \ S) (e3 \ S))
    (S : Finset (Fin n)) :
    ∃ Φ : Finset (Fin n), Φ.card ≤ 2 * (t + 1) ∧
      (S.card = t → ∀ e ∈ H, S ⊆ e → ((e \ S) ∩ Φ).Nonempty) := by
  by_cases hSt : S.card = t
  · let HS := H.filter (fun e => S ⊆ e)
    by_cases hHS : HS.Nonempty
    · obtain ⟨e1, he1⟩ := hHS
      rcases Finset.mem_filter.mp he1 with ⟨he1H, hSe1⟩
      have hc1 : (e1 \ S).card = t + 1 := by
        rw [card_sdiff_of_sub hSe1, hUnif e1 he1H, hSt]
        omega
      by_cases hdisj2 : ∃ e2 ∈ HS, Disjoint (e1 \ S) (e2 \ S)
      · obtain ⟨e2, he2, h12⟩ := hdisj2
        rcases Finset.mem_filter.mp he2 with ⟨he2H, hSe2⟩
        have hc2 : (e2 \ S).card = t + 1 := by
          rw [card_sdiff_of_sub hSe2, hUnif e2 he2H, hSt]
          omega
        refine ⟨(e1 \ S) ∪ (e2 \ S), ?_, fun _ e3 he3H hSe3 => ?_⟩
        · calc ((e1 \ S) ∪ (e2 \ S)).card
              ≤ (e1 \ S).card + (e2 \ S).card := Finset.card_union_le _ _
            _ = 2 * (t + 1) := by omega
        · rw [← Finset.not_disjoint_iff_nonempty_inter]
          intro h312
          rw [Finset.disjoint_union_right] at h312
          exact hNoSun ⟨e1, e2, e3, S, he1H, he2H, he3H, hSt, hSe1, hSe2, hSe3,
            h12, h312.1.symm, h312.2.symm⟩
      · refine ⟨e1 \ S, by omega, fun _ e2 he2H hSe2 => ?_⟩
        have he2HS : e2 ∈ HS := Finset.mem_filter.mpr ⟨he2H, hSe2⟩
        rw [← Finset.not_disjoint_iff_nonempty_inter]
        exact fun h21 => hdisj2 ⟨e2, he2HS, h21.symm⟩
    · rw [Finset.not_nonempty_iff_eq_empty] at hHS
      refine ⟨∅, by simp, fun _ e heH hSe => ?_⟩
      have hmem : e ∈ HS := Finset.mem_filter.mpr ⟨heH, hSe⟩
      rw [hHS] at hmem
      exact absurd hmem (Finset.notMem_empty e)
  · exact ⟨∅, by simp, fun h => absurd h hSt⟩

private lemma sunflower_bound_balanced {t n : ℕ} (H : Finset (Finset (Fin n)))
    (hUnif : ∀ e ∈ H, e.card = 2 * t + 1)
    (hNoSun : ¬ ∃ (e1 e2 e3 S : Finset (Fin n)),
      e1 ∈ H ∧ e2 ∈ H ∧ e3 ∈ H ∧ S.card = t ∧ S ⊆ e1 ∧ S ⊆ e2 ∧ S ⊆ e3 ∧
      Disjoint (e1 \ S) (e2 \ S) ∧ Disjoint (e1 \ S) (e3 \ S) ∧ Disjoint (e2 \ S) (e3 \ S)) :
    H.card ≤ C_sun t * n ^ t := by
  let Φ : Finset (Fin n) → Finset (Fin n) :=
    fun S => (exists_link_cover H hUnif hNoSun S).choose
  have hΦ_card : ∀ S : Finset (Fin n), (Φ S).card ≤ 2 * (t + 1) :=
    fun S => (exists_link_cover H hUnif hNoSun S).choose_spec.1
  have hΦ_cov : ∀ S : Finset (Fin n), S.card = t → ∀ e ∈ H, S ⊆ e → ((e \ S) ∩ Φ S).Nonempty :=
    fun S => (exists_link_cover H hUnif hNoSun S).choose_spec.2
  let Uf : (SubT t → Fin (2 * t + 1)) → Finset (Fin (2 * t + 1) → Fin n) :=
    fun f => Finset.univ.filter (fun u => ∀ I : SubT t, u (f I) ∈ Φ (I.1.image u))
  have hUf_bound : ∀ f : SubT t → Fin (2 * t + 1), (∀ I : SubT t, f I ∉ I.1) →
      (Uf f).card ≤ n ^ t * (2 * (t + 1)) ^ (t + 1) := by
    intro f hf
    let res : ∀ C : Finset (Fin (2 * t + 1)), (Fin (2 * t + 1) → Fin n) → ({x // x ∈ C} → Fin n) :=
      fun C u x => u x.1
    have hreach_bound : ∀ {C : Finset (Fin (2 * t + 1))}, Reachable f C →
        ((Uf f).image (res C)).card ≤ n ^ t * (2 * (t + 1)) ^ (C.card - t) := by
      intro C hRC
      induction hRC with
      | base J =>
        rw [J.2, Nat.sub_self, pow_zero, mul_one]
        calc ((Uf f).image (res J.1)).card
            ≤ Fintype.card ({x // x ∈ J.1} → Fin n) := Finset.card_le_univ _
          _ = n ^ J.1.card := by simp
          _ = n ^ t := by rw [J.2]
      | @step C _hC I hIC hmem ih =>
        let C' := insert (f I) C
        let RC := (Uf f).image (res C)
        let RC' := (Uf f).image (res C')
        let Sg : ({x // x ∈ C} → Fin n) → Finset (Fin n) :=
          fun g => (C.attach.filter (fun x => x.1 ∈ I.1)).image g
        let SigmaSet := RC.sigma (fun g => Φ (Sg g))
        let ψ : ({x // x ∈ C'} → Fin n) → Σ (_ : {x // x ∈ C} → Fin n), Fin n :=
          fun g' => ⟨fun x => g' ⟨x.1, Finset.mem_insert_of_mem x.2⟩,
            g' ⟨f I, Finset.mem_insert_self (f I) C⟩⟩
        have hψ_inj : Function.Injective ψ := by
          intro g1 g2 hEq
          have h1 : (ψ g1).1 = (ψ g2).1 := congrArg Sigma.fst hEq
          have h2 : (ψ g1).2 = (ψ g2).2 := eq_of_heq (Sigma.ext_iff.mp hEq).2
          funext ⟨x, hx⟩
          rcases Finset.mem_insert.mp hx with rfl | hxC
          · exact h2
          · exact congrFun h1 ⟨x, hxC⟩
        have hψ_maps : RC'.image ψ ⊆ SigmaSet := by
          intro p hp
          rcases Finset.mem_image.mp hp with ⟨g', hg', rfl⟩
          rcases Finset.mem_image.mp hg' with ⟨u, huUf, rfl⟩
          refine Finset.mem_sigma.mpr ⟨Finset.mem_image_of_mem (res C) huUf, ?_⟩
          have hSg_eq : Sg (res C u) = I.1.image u := by
            ext v
            simp only [Sg, res, Finset.mem_image, Finset.mem_filter, Finset.mem_attach, true_and,
              Subtype.exists]
            constructor
            · rintro ⟨a, _haC, haI, rfl⟩
              exact ⟨a, haI, rfl⟩
            · rintro ⟨a, haI, rfl⟩
              exact ⟨a, hIC haI, haI, rfl⟩
          rw [hSg_eq]
          exact (Finset.mem_filter.mp huUf).2 I
        have hC_ge : t ≤ C.card := calc
          t = I.1.card := I.2.symm
          _ ≤ C.card := Finset.card_le_card hIC
        have hC'_card : C'.card - t = (C.card - t) + 1 := by
          have hc : C'.card = C.card + 1 := by
            dsimp [C']
            rw [Finset.card_insert_eq_ite, if_neg hmem]
          omega
        calc RC'.card
            = (RC'.image ψ).card := (Finset.card_image_of_injective RC' hψ_inj).symm
          _ ≤ SigmaSet.card := Finset.card_le_card hψ_maps
          _ = ∑ g ∈ RC, (Φ (Sg g)).card := Finset.card_sigma RC (fun g => Φ (Sg g))
          _ ≤ ∑ _g ∈ RC, 2 * (t + 1) := Finset.sum_le_sum fun g _ => hΦ_card (Sg g)
          _ = RC.card * (2 * (t + 1)) := by rw [Finset.sum_const, smul_eq_mul]
          _ ≤ n ^ t * (2 * (t + 1)) ^ (C.card - t) * (2 * (t + 1)) :=
              Nat.mul_le_mul_right _ ih
          _ = n ^ t * (2 * (t + 1)) ^ (C'.card - t) := by
              rw [hC'_card, pow_succ, mul_assoc]
    have huniv_inj : Function.Injective (res Finset.univ) := by
      intro u1 u2 hEq
      funext i
      exact congrFun hEq ⟨i, Finset.mem_univ i⟩
    have hcard_univ : (Finset.univ : Finset (Fin (2 * t + 1))).card - t = t + 1 := by
      rw [Finset.card_univ, Fintype.card_fin]
      omega
    calc (Uf f).card
        = ((Uf f).image (res Finset.univ)).card :=
            (Finset.card_image_of_injective (Uf f) huniv_inj).symm
      _ ≤ n ^ t * (2 * (t + 1)) ^ ((Finset.univ : Finset (Fin (2 * t + 1))).card - t) :=
            hreach_bound (reachable_univ f hf)
      _ = n ^ t * (2 * (t + 1)) ^ (t + 1) := by rw [hcard_univ]
  let GoodF : Finset (SubT t → Fin (2 * t + 1)) :=
    Finset.univ.filter (fun f => ∀ I : SubT t, f I ∉ I.1)
  let tupleOf : ∀ e : {e // e ∈ H}, Fin (2 * t + 1) → Fin n :=
    fun e i => e.1.orderEmbOfFin (hUnif e.1 e.2) i
  have htuple_inj : Function.Injective tupleOf := by
    intro e1 e2 hEq
    apply Subtype.ext
    have hr1 : Finset.univ.image (tupleOf e1) = e1.1 :=
      univ_image_orderEmbOfFin e1.1 (hUnif e1.1 e1.2)
    have hr2 : Finset.univ.image (tupleOf e2) = e2.1 :=
      univ_image_orderEmbOfFin e2.1 (hUnif e2.1 e2.2)
    rw [← hr1, ← hr2, hEq]
  have htuple_mem : ∀ e : {e // e ∈ H}, ∃ f ∈ GoodF, tupleOf e ∈ Uf f := by
    intro e
    let u := tupleOf e
    have hu_inj : Function.Injective u := (e.1.orderEmbOfFin (hUnif e.1 e.2)).injective
    have hu_img : Finset.univ.image u = e.1 :=
      univ_image_orderEmbOfFin e.1 (hUnif e.1 e.2)
    have hex_j : ∀ I : SubT t, ∃ j : Fin (2 * t + 1), j ∉ I.1 ∧ u j ∈ Φ (I.1.image u) := by
      intro I
      let S := I.1.image u
      have hS_card : S.card = t := by
        rw [Finset.card_image_of_injective I.1 hu_inj, I.2]
      have hS_sub : S ⊆ e.1 := by
        rw [← hu_img]
        exact Finset.image_subset_image (Finset.subset_univ I.1)
      obtain ⟨v, hv⟩ := hΦ_cov S hS_card e.1 e.2 hS_sub
      rcases Finset.mem_inter.mp hv with ⟨hveS, hvΦ⟩
      rcases Finset.mem_sdiff.mp hveS with ⟨hve, hvnotS⟩
      rw [← hu_img] at hve
      rcases Finset.mem_image.mp hve with ⟨j, _, rfl⟩
      refine ⟨j, fun hjI => hvnotS (Finset.mem_image_of_mem u hjI), hvΦ⟩
    let f : SubT t → Fin (2 * t + 1) := fun I => (hex_j I).choose
    refine ⟨f, Finset.mem_filter.mpr ⟨Finset.mem_univ f, fun I => (hex_j I).choose_spec.1⟩, ?_⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, fun I => (hex_j I).choose_spec.2⟩
  have hH_sub : H.attach.image tupleOf ⊆ GoodF.biUnion Uf := by
    intro u hu
    rcases Finset.mem_image.mp hu with ⟨e, _, rfl⟩
    obtain ⟨f, hfG, huUf⟩ := htuple_mem e
    exact Finset.mem_biUnion.mpr ⟨f, hfG, huUf⟩
  have hGoodF_card : GoodF.card ≤ (2 * t + 1) ^ Nat.choose (2 * t + 1) t := by
    calc GoodF.card
        ≤ Fintype.card (SubT t → Fin (2 * t + 1)) := Finset.card_le_univ GoodF
      _ = (2 * t + 1) ^ Fintype.card (SubT t) := by simp
      _ = (2 * t + 1) ^ Nat.choose (2 * t + 1) t := by
          congr 1
          have hpow : Fintype.card (SubT t) =
              ((Finset.univ : Finset (Fin (2 * t + 1))).powersetCard t).card := by
            rw [← Fintype.card_coe]
            refine Fintype.card_congr ⟨fun x => ⟨x.1, Finset.mem_powersetCard.mpr
              ⟨Finset.subset_univ _, x.2⟩⟩, fun x => ⟨x.1, (Finset.mem_powersetCard.mp x.2).2⟩,
              fun _ => rfl, fun _ => rfl⟩
          rw [hpow, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]
  calc H.card
      = H.attach.card := (Finset.card_attach).symm
    _ = (H.attach.image tupleOf).card := (Finset.card_image_of_injective _ htuple_inj).symm
    _ ≤ (GoodF.biUnion Uf).card := Finset.card_le_card hH_sub
    _ ≤ ∑ f ∈ GoodF, (Uf f).card := Finset.card_biUnion_le
    _ ≤ ∑ _f ∈ GoodF, n ^ t * (2 * (t + 1)) ^ (t + 1) :=
        Finset.sum_le_sum fun f hf => hUf_bound f (Finset.mem_filter.mp hf).2
    _ = GoodF.card * (n ^ t * (2 * (t + 1)) ^ (t + 1)) := by
        rw [Finset.sum_const, smul_eq_mul]
    _ ≤ (2 * t + 1) ^ Nat.choose (2 * t + 1) t * (n ^ t * (2 * (t + 1)) ^ (t + 1)) :=
        Nat.mul_le_mul_right _ hGoodF_card
    _ = C_sun t * n ^ t := by
        dsimp [C_sun]
        ring

private lemma T_ge_of_cliqueFree {q n r : ℕ} (A : Finset (Fin n → Fin q))
    (hA : ((hammingGraph q n r).induce (A : Set (Fin n → Fin q))).CliqueFree 3) :
    A.card ≤ T q n r := by
  apply le_csSup
  · refine ⟨q ^ n, ?_⟩
    rintro k ⟨B, rfl, _⟩
    calc B.card ≤ Fintype.card (Fin n → Fin q) := Finset.card_le_univ B
      _ = q ^ n := by simp
  · exact ⟨A, rfl, hA⟩

private lemma exists_T_achiever (q n r : ℕ) :
    ∃ A : Finset (Fin n → Fin q), A.card = T q n r ∧
      ((hammingGraph q n r).induce (A : Set (Fin n → Fin q))).CliqueFree 3 := by
  let S : Set ℕ := {k | ∃ A : Finset (Fin n → Fin q), A.card = k ∧
    ((hammingGraph q n r).induce (A : Set (Fin n → Fin q))).CliqueFree 3}
  have hne : S.Nonempty := by
    refine ⟨0, ∅, Finset.card_empty, ?_⟩
    intro C hC
    have h3 : C.card = 3 := hC.card_eq
    obtain ⟨x, _⟩ := Finset.card_pos.mp (by omega : 0 < C.card)
    exact Finset.notMem_empty x.1 x.2
  have hbdd : BddAbove S := by
    refine ⟨q ^ n, ?_⟩
    rintro k ⟨B, rfl, _⟩
    calc B.card ≤ Fintype.card (Fin n → Fin q) := Finset.card_le_univ B
      _ = q ^ n := by simp
  exact Nat.sSup_mem hne hbdd

private lemma cliqueFree_of_isometry {q1 q2 n r : ℕ}
    (A : Finset (Fin n → Fin q2))
    (hA : ((hammingGraph q2 n r).induce (A : Set (Fin n → Fin q2))).CliqueFree 3)
    (ι : (Fin n → Fin q1) → (Fin n → Fin q2))
    (hι_inj : Function.Injective ι)
    (hι_dist : ∀ u v, hammingDist (ι u) (ι v) = hammingDist u v)
    (B : Finset (Fin n → Fin q1))
    (hBA : ∀ u ∈ B, ι u ∈ A) :
    ((hammingGraph q1 n r).induce (B : Set (Fin n → Fin q1))).CliqueFree 3 := by
  intro C hC
  obtain ⟨a, b, d, hab, had, hbd, hC_eq⟩ := Finset.card_eq_three.mp hC.card_eq
  let a' : (A : Set (Fin n → Fin q2)) := ⟨ι a.1, hBA a.1 a.2⟩
  let b' : (A : Set (Fin n → Fin q2)) := ⟨ι b.1, hBA b.1 b.2⟩
  let d' : (A : Set (Fin n → Fin q2)) := ⟨ι d.1, hBA d.1 d.2⟩
  have hab' : a' ≠ b' := fun h => hab (Subtype.ext (hι_inj (Subtype.ext_iff.mp h)))
  have had' : a' ≠ d' := fun h => had (Subtype.ext (hι_inj (Subtype.ext_iff.mp h)))
  have hbd' : b' ≠ d' := fun h => hbd (Subtype.ext (hι_inj (Subtype.ext_iff.mp h)))
  have hadj_lift : ∀ x y : (B : Set (Fin n → Fin q1)),
      (hammingGraph q1 n r).Adj x.1 y.1 → (hammingGraph q2 n r).Adj (ι x.1) (ι y.1) := by
    intro x y ⟨hne, hrel⟩
    refine ⟨fun h => hne (hι_inj h), ?_⟩
    rcases hrel with h | h
    · left; dsimp only; rw [hι_dist, h]
    · right; dsimp only; rw [hι_dist, h]
  have hab_adj : (hammingGraph q2 n r).Adj a'.1 b'.1 :=
    hadj_lift a b (hC.isClique (by rw [hC_eq]; simp) (by rw [hC_eq]; simp) hab)
  have had_adj : (hammingGraph q2 n r).Adj a'.1 d'.1 :=
    hadj_lift a d (hC.isClique (by rw [hC_eq]; simp) (by rw [hC_eq]; simp) had)
  have hbd_adj : (hammingGraph q2 n r).Adj b'.1 d'.1 :=
    hadj_lift b d (hC.isClique (by rw [hC_eq]; simp) (by rw [hC_eq]; simp) hbd)
  let C' : Finset (A : Set (Fin n → Fin q2)) := {a', b', d'}
  have hC'_card : C'.card = 3 := by
    dsimp only [C']
    rw [Finset.card_insert_eq_ite, if_neg (by simp [hab', had']),
        Finset.card_insert_eq_ite, if_neg (by simp [hbd']), Finset.card_singleton]
  refine hA C' ⟨?_, hC'_card⟩
  intro x hx y hy hxy
  dsimp only [C'] at hx hy
  rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  · exact absurd rfl hxy
  · exact hab_adj
  · exact had_adj
  · exact hab_adj.symm
  · exact absurd rfl hxy
  · exact hbd_adj
  · exact had_adj.symm
  · exact hbd_adj.symm
  · exact absurd rfl hxy

private def supp2 {n : ℕ} (u : Fin n → Fin 2) : Finset (Fin n) :=
  Finset.univ.filter (fun i => u i = 1)

private def ind2 {n : ℕ} (E : Finset (Fin n)) : Fin n → Fin 2 :=
  fun i => if i ∈ E then 1 else 0

private lemma supp2_ind2 {n : ℕ} (E : Finset (Fin n)) : supp2 (ind2 E) = E := by
  ext i
  simp [supp2, ind2]

private lemma ind2_supp2 {n : ℕ} (u : Fin n → Fin 2) : ind2 (supp2 u) = u := by
  funext i
  simp only [ind2, supp2, Finset.mem_filter, Finset.mem_univ, true_and]
  have hi : (u i).1 = 0 ∨ (u i).1 = 1 := by omega
  rcases hi with h0 | h1
  · have hu0 : u i = 0 := Fin.ext h0
    simp [hu0]
  · have hu1 : u i = 1 := Fin.ext h1
    simp [hu1]

private lemma layer_cliqueFree_bound {n t : ℕ} (B : Finset (Fin n → Fin 2))
    (hB : ((hammingGraph 2 n (2 * (t + 1))).induce (B : Set (Fin n → Fin 2))).CliqueFree 3) :
    (B.filter (fun u => (supp2 u).card = 2 * t + 1)).card ≤ C_sun t * n ^ t := by
  let BL := B.filter (fun u => (supp2 u).card = 2 * t + 1)
  let H := BL.image supp2
  have hsupp_inj : Function.Injective (@supp2 n) :=
    Function.LeftInverse.injective ind2_supp2
  have hUnif : ∀ e ∈ H, e.card = 2 * t + 1 := by
    intro e he
    rcases Finset.mem_image.mp he with ⟨u, hu, rfl⟩
    exact (Finset.mem_filter.mp hu).2
  have hdist_petal : ∀ (e1 e2 S : Finset (Fin n)),
      e1.card = 2 * t + 1 → e2.card = 2 * t + 1 → S.card = t → S ⊆ e1 → S ⊆ e2 →
      Disjoint (e1 \ S) (e2 \ S) → hammingDist (ind2 e1) (ind2 e2) = 2 * (t + 1) := by
    intro e1 e2 S hc1 hc2 hcS hS1 hS2 hdisj
    have hfilt : Finset.univ.filter (fun i : Fin n => ind2 e1 i ≠ ind2 e2 i) =
        (e1 \ S) ∪ (e2 \ S) := by
      ext i
      rw [Finset.mem_filter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_sdiff]
      dsimp only [ind2]
      by_cases hi1 : i ∈ e1 <;> by_cases hi2 : i ∈ e2
      · constructor
        · rintro ⟨_, hne⟩
          rw [if_pos hi1, if_pos hi2] at hne
          exact absurd rfl hne
        · rintro (⟨_, hiS⟩ | ⟨_, hiS⟩)
          · exact absurd (Finset.mem_sdiff.mpr ⟨hi2, hiS⟩)
              (Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hi1, hiS⟩))
          · exact absurd (Finset.mem_sdiff.mpr ⟨hi2, hiS⟩)
              (Finset.disjoint_left.mp hdisj (Finset.mem_sdiff.mpr ⟨hi1, hiS⟩))
      · constructor
        · intro _
          exact Or.inl ⟨hi1, fun hiS => hi2 (hS2 hiS)⟩
        · intro _
          refine ⟨Finset.mem_univ i, ?_⟩
          rw [if_pos hi1, if_neg hi2]
          decide
      · constructor
        · intro _
          exact Or.inr ⟨hi2, fun hiS => hi1 (hS1 hiS)⟩
        · intro _
          refine ⟨Finset.mem_univ i, ?_⟩
          rw [if_neg hi1, if_pos hi2]
          decide
      · constructor
        · rintro ⟨_, hne⟩
          rw [if_neg hi1, if_neg hi2] at hne
          exact absurd rfl hne
        · rintro (⟨h1, _⟩ | ⟨h2, _⟩)
          · exact absurd h1 hi1
          · exact absurd h2 hi2
    change (Finset.univ.filter (fun i : Fin n => ind2 e1 i ≠ ind2 e2 i)).card = 2 * (t + 1)
    rw [hfilt, Finset.card_union_of_disjoint hdisj, card_sdiff_of_sub hS1,
      card_sdiff_of_sub hS2, hc1, hc2, hcS]
    omega
  have hNoSun : ¬ ∃ (e1 e2 e3 S : Finset (Fin n)),
      e1 ∈ H ∧ e2 ∈ H ∧ e3 ∈ H ∧ S.card = t ∧ S ⊆ e1 ∧ S ⊆ e2 ∧ S ⊆ e3 ∧
      Disjoint (e1 \ S) (e2 \ S) ∧ Disjoint (e1 \ S) (e3 \ S) ∧ Disjoint (e2 \ S) (e3 \ S) := by
    rintro ⟨e1, e2, e3, S, he1, he2, he3, hcS, hS1, hS2, hS3, hd12, hd13, hd23⟩
    have memB : ∀ e ∈ H, ind2 e ∈ B := by
      intro e he
      rcases Finset.mem_image.mp he with ⟨u, huBL, rfl⟩
      rw [ind2_supp2]
      exact (Finset.mem_filter.mp huBL).1
    let x1 : (B : Set (Fin n → Fin 2)) := ⟨ind2 e1, memB e1 he1⟩
    let x2 : (B : Set (Fin n → Fin 2)) := ⟨ind2 e2, memB e2 he2⟩
    let x3 : (B : Set (Fin n → Fin 2)) := ⟨ind2 e3, memB e3 he3⟩
    have h12d := hdist_petal e1 e2 S (hUnif e1 he1) (hUnif e2 he2) hcS hS1 hS2 hd12
    have h13d := hdist_petal e1 e3 S (hUnif e1 he1) (hUnif e3 he3) hcS hS1 hS3 hd13
    have h23d := hdist_petal e2 e3 S (hUnif e2 he2) (hUnif e3 he3) hcS hS2 hS3 hd23
    have hadj_of_d : ∀ u v : Fin n → Fin 2, hammingDist u v = 2 * (t + 1) →
        (hammingGraph 2 n (2 * (t + 1))).Adj u v := by
      intro u v hd
      refine ⟨fun hEq => ?_, Or.inl hd⟩
      rw [hEq, hammingDist_self] at hd
      omega
    have ha12 := hadj_of_d x1.1 x2.1 h12d
    have ha13 := hadj_of_d x1.1 x3.1 h13d
    have ha23 := hadj_of_d x2.1 x3.1 h23d
    have hx12 : x1 ≠ x2 := fun h => ha12.1 (Subtype.ext_iff.mp h)
    have hx13 : x1 ≠ x3 := fun h => ha13.1 (Subtype.ext_iff.mp h)
    have hx23 : x2 ≠ x3 := fun h => ha23.1 (Subtype.ext_iff.mp h)
    let C3 : Finset (B : Set (Fin n → Fin 2)) := {x1, x2, x3}
    have hC3_card : C3.card = 3 := by
      dsimp only [C3]
      rw [Finset.card_insert_eq_ite, if_neg (by simp [hx12, hx13]),
          Finset.card_insert_eq_ite, if_neg (by simp [hx23]), Finset.card_singleton]
    refine hB C3 ⟨?_, hC3_card⟩
    intro a ha b hb hab
    dsimp only [C3] at ha hb
    rw [Finset.mem_coe, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · exact absurd rfl hab
    · exact ha12
    · exact ha13
    · exact ha12.symm
    · exact absurd rfl hab
    · exact ha23
    · exact ha13.symm
    · exact ha23.symm
    · exact absurd rfl hab
  calc BL.card
      = H.card := (Finset.card_image_of_injective BL hsupp_inj).symm
    _ ≤ C_sun t * n ^ t := sunflower_bound_balanced H hUnif hNoSun

private lemma T_two_bound (n t : ℕ) :
    T 2 n (2 * (t + 1)) * Nat.choose n (2 * t + 1) ≤ 2 ^ n * (C_sun t * n ^ t) := by
  obtain ⟨B, hBcard, hB⟩ := exists_T_achiever 2 n (2 * (t + 1))
  rw [← hBcard]
  let Lk : Finset (Fin n → Fin 2) :=
    ((Finset.univ : Finset (Fin n)).powersetCard (2 * t + 1)).image ind2
  have hind2_inj : Function.Injective (@ind2 n) :=
    Function.LeftInverse.injective supp2_ind2
  have hLk_card : Lk.card = Nat.choose n (2 * t + 1) := by
    rw [Finset.card_image_of_injective _ hind2_inj, Finset.card_powersetCard,
      Finset.card_univ, Fintype.card_fin]
  have hmem_Lk : ∀ u : Fin n → Fin 2, u ∈ Lk ↔ (supp2 u).card = 2 * t + 1 := by
    intro u
    simp only [Lk, Finset.mem_image, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨E, hEc, rfl⟩
      rw [supp2_ind2, hEc]
    · intro huc
      exact ⟨supp2 u, huc, ind2_supp2 u⟩
  have hshift_bound : ∀ v : Fin n → Fin 2,
      (Lk.filter (fun u => u - v ∈ B)).card ≤ C_sun t * n ^ t := by
    intro v
    let Bv := B.image (fun x => x + v)
    have hsub_inj : Function.Injective (fun u : Fin n → Fin 2 => u - v) := sub_left_injective
    have hsub_dist : ∀ u w : Fin n → Fin 2, hammingDist (u - v) (w - v) = hammingDist u w := by
      intro u w
      simp only [hammingDist, Pi.sub_apply, ne_eq, sub_left_inj]
    have hBv_cf :
        ((hammingGraph 2 n (2 * (t + 1))).induce (Bv : Set (Fin n → Fin 2))).CliqueFree 3 := by
      refine cliqueFree_of_isometry B hB (fun u => u - v) hsub_inj hsub_dist Bv ?_
      intro u hu
      rcases Finset.mem_image.mp hu with ⟨x, hxB, rfl⟩
      simpa using hxB
    have hEq :
        Lk.filter (fun u => u - v ∈ B) = Bv.filter (fun u => (supp2 u).card = 2 * t + 1) := by
      ext u
      simp only [Finset.mem_filter, hmem_Lk, Bv, Finset.mem_image]
      constructor
      · rintro ⟨huc, huB⟩
        exact ⟨⟨u - v, huB, sub_add_cancel u v⟩, huc⟩
      · rintro ⟨⟨x, hxB, rfl⟩, huc⟩
        rw [add_sub_cancel_right]
        exact ⟨huc, hxB⟩
    rw [hEq]
    exact layer_cliqueFree_bound Bv hBv_cf
  have hdouble :
      B.card * Lk.card = ∑ v : Fin n → Fin 2, (Lk.filter (fun u => u - v ∈ B)).card := by
    calc B.card * Lk.card
        = ∑ _x ∈ B, ∑ _u ∈ Lk, (1 : ℕ) := by
            simp [Finset.sum_const]
      _ = ∑ u ∈ Lk, ∑ _x ∈ B, (1 : ℕ) := Finset.sum_comm
      _ = ∑ u ∈ Lk, ∑ v : Fin n → Fin 2, if u - v ∈ B then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            have hbij :
                (Finset.univ.filter (fun v : Fin n → Fin 2 => u - v ∈ B)).card = B.card := by
              have himg : B.image (fun x => u - x) =
                  Finset.univ.filter (fun v : Fin n → Fin 2 => u - v ∈ B) := by
                ext v
                simp only [Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
                constructor
                · rintro ⟨x, hxB, rfl⟩
                  simpa using hxB
                · intro huvB
                  exact ⟨u - v, huvB, sub_sub_cancel u v⟩
              have hinj : Function.Injective (fun x : Fin n → Fin 2 => u - x) :=
                fun x y h => sub_right_inj.mp h
              rw [← himg, Finset.card_image_of_injective B hinj]
            rw [← Finset.sum_filter]
            simp [hbij]
      _ = ∑ v : Fin n → Fin 2, ∑ u ∈ Lk, if u - v ∈ B then 1 else 0 := Finset.sum_comm
      _ = ∑ v : Fin n → Fin 2, (Lk.filter (fun u => u - v ∈ B)).card := by
            refine Finset.sum_congr rfl fun v _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  rw [← hLk_card, hdouble]
  calc ∑ v : Fin n → Fin 2, (Lk.filter (fun u => u - v ∈ B)).card
      ≤ ∑ _v : Fin n → Fin 2, C_sun t * n ^ t := Finset.sum_le_sum fun v _ => hshift_bound v
    _ = 2 ^ n * (C_sun t * n ^ t) := by
        simp [Finset.sum_const, smul_eq_mul]

private lemma alphabet_restriction (q n r : ℕ) (hq : 2 ≤ q) :
    2 ^ n * T q n r ≤ q ^ n * T 2 n r := by
  obtain ⟨A, hAcard, hA⟩ := exists_T_achiever q n r
  rw [← hAcard]
  let Pairs : Finset (Fin q × Fin q) := Finset.univ.filter (fun p => p.1 ≠ p.2)
  have hPairs_card : Pairs.card = q * (q - 1) := by
    have hbij : Pairs = (Finset.univ.sigma (fun a : Fin q => Finset.univ.erase a)).image
        (fun s => (s.1, s.2)) := by
      ext ⟨a, b⟩
      simp [Pairs, Finset.mem_erase, ne_comm]
    have hinj : Function.Injective (fun s : Σ (_ : Fin q), Fin q => (s.1, s.2)) := by
      rintro ⟨a1, b1⟩ ⟨a2, b2⟩ h
      cases h
      rfl
    rw [hbij, Finset.card_image_of_injective _ hinj, Finset.card_sigma]
    have herase : ∀ a : Fin q, (Finset.univ.erase a).card = q - 1 := by
      intro a
      rw [Finset.card_erase_of_mem (Finset.mem_univ a), Finset.card_univ, Fintype.card_fin]
    simp [herase, Finset.sum_const, smul_eq_mul]
  let Ω : Finset (Fin n → Fin q × Fin q) := Fintype.piFinset (fun _ : Fin n => Pairs)
  have hΩ_card : Ω.card = q ^ n * (q - 1) ^ n := by
    rw [Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
      hPairs_card, mul_pow]
  let emb : (Fin n → Fin q × Fin q) → (Fin n → Fin 2) → (Fin n → Fin q) :=
    fun φ u i => if (u i).1 = 0 then (φ i).1 else (φ i).2
  have hemb_bound : ∀ φ ∈ Ω,
      (Finset.univ.filter (fun u : Fin n → Fin 2 => emb φ u ∈ A)).card ≤ T 2 n r := by
    intro φ hφ
    have hφ_ne : ∀ i : Fin n, (φ i).1 ≠ (φ i).2 :=
      fun i => (Finset.mem_filter.mp ((Fintype.mem_piFinset.mp hφ) i)).2
    have hinj : Function.Injective (emb φ) := by
      intro u v huv
      funext i
      have hi := congrFun huv i
      dsimp [emb] at hi
      have hu : (u i).1 = 0 ∨ (u i).1 = 1 := by omega
      have hv : (v i).1 = 0 ∨ (v i).1 = 1 := by omega
      rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
      · exact Fin.ext (hu0.trans hv0.symm)
      · simp [hu0, hv1] at hi
        exact absurd hi (hφ_ne i)
      · simp [hu1, hv0] at hi
        exact absurd hi.symm (hφ_ne i)
      · exact Fin.ext (hu1.trans hv1.symm)
    have hdist : ∀ u v : Fin n → Fin 2, hammingDist (emb φ u) (emb φ v) = hammingDist u v := by
      intro u v
      simp only [hammingDist]
      congr 1
      ext i
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, emb]
      have hu : (u i).1 = 0 ∨ (u i).1 = 1 := by omega
      have hv : (v i).1 = 0 ∨ (v i).1 = 1 := by omega
      rcases hu with hu0 | hu1 <;> rcases hv with hv0 | hv1
      · have hEq : u i = v i := Fin.ext (hu0.trans hv0.symm)
        simp [hv0, hEq]
      · have hNe : u i ≠ v i := fun h => by omega
        simp [hu0, hv1, hNe, hφ_ne i]
      · have hNe : u i ≠ v i := fun h => by omega
        simp [hu1, hv0, hNe, (hφ_ne i).symm]
      · have hEq : u i = v i := Fin.ext (hu1.trans hv1.symm)
        simp [hv1, hEq]
    let Bφ := Finset.univ.filter (fun u : Fin n → Fin 2 => emb φ u ∈ A)
    have hcf : ((hammingGraph 2 n r).induce (Bφ : Set (Fin n → Fin 2))).CliqueFree 3 :=
      cliqueFree_of_isometry A hA (emb φ) hinj hdist Bφ (fun _ hu => (Finset.mem_filter.mp hu).2)
    exact T_ge_of_cliqueFree Bφ hcf
  have hfiber_card : ∀ (x : Fin n → Fin q) (u : Fin n → Fin 2),
      (Ω.filter (fun φ => emb φ u = x)).card = (q - 1) ^ n := by
    intro x u
    let Rest := Fintype.piFinset (fun i : Fin n => Finset.univ.erase (x i))
    let mkPhi : (Fin n → Fin q) → (Fin n → Fin q × Fin q) :=
      fun y i => if (u i).1 = 0 then (x i, y i) else (y i, x i)
    have hmk_inj : Function.Injective mkPhi := by
      intro y1 y2 hEq
      funext i
      have hi := congrFun hEq i
      dsimp [mkPhi] at hi
      split_ifs at hi with h0
      · exact (Prod.mk.inj hi).2
      · exact (Prod.mk.inj hi).1
    have himg : Rest.image mkPhi = Ω.filter (fun φ => emb φ u = x) := by
      ext φ
      simp only [Rest, Ω, Finset.mem_image, Fintype.mem_piFinset, Finset.mem_erase,
        Finset.mem_univ, and_true, true_and, Finset.mem_filter, Pairs]
      constructor
      · rintro ⟨y, hy, rfl⟩
        refine ⟨fun i => ?_, ?_⟩
        · dsimp [mkPhi]
          split_ifs with h0
          · exact (hy i).symm
          · exact hy i
        · funext i
          dsimp [emb, mkPhi]
          split_ifs <;> rfl
      · rintro ⟨hφ, hemb⟩
        refine ⟨fun i => if (u i).1 = 0 then (φ i).2 else (φ i).1, fun i => ?_, ?_⟩
        · have hx_eq := (congrFun hemb i).symm
          dsimp only [emb] at hx_eq ⊢
          split_ifs with h0
          · rw [if_pos h0] at hx_eq
            rw [hx_eq]
            exact (hφ i).symm
          · rw [if_neg h0] at hx_eq
            rw [hx_eq]
            exact hφ i
        · funext i
          have hx_eq := congrFun hemb i
          dsimp only [emb, mkPhi] at hx_eq ⊢
          split_ifs with h0
          · rw [if_pos h0] at hx_eq
            exact Prod.ext hx_eq.symm rfl
          · rw [if_neg h0] at hx_eq
            exact Prod.ext rfl hx_eq.symm
    rw [← himg, Finset.card_image_of_injective Rest hmk_inj, Fintype.card_piFinset]
    have herase : ∀ i : Fin n, (Finset.univ.erase (x i)).card = q - 1 := by
      intro i
      rw [Finset.card_erase_of_mem (Finset.mem_univ (x i)), Finset.card_univ, Fintype.card_fin]
    simp [herase, Finset.prod_const]
  have hdouble :
      2 ^ n * A.card * (q - 1) ^ n =
        ∑ φ ∈ Ω, (Finset.univ.filter (fun u : Fin n → Fin 2 => emb φ u ∈ A)).card := by
    calc 2 ^ n * A.card * (q - 1) ^ n
        = ∑ _u : Fin n → Fin 2, ∑ _x ∈ A, (q - 1) ^ n := by
            simp [Finset.sum_const, smul_eq_mul, mul_assoc]
      _ = ∑ u : Fin n → Fin 2, ∑ x ∈ A, (Ω.filter (fun φ => emb φ u = x)).card := by
            refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun x _ => ?_
            exact (hfiber_card x u).symm
      _ = ∑ u : Fin n → Fin 2, (Ω.filter (fun φ => emb φ u ∈ A)).card := by
            refine Finset.sum_congr rfl fun u _ => ?_
            let ΩA := Ω.filter (fun φ => emb φ u ∈ A)
            have hfib : ΩA.card = ∑ x ∈ A, (ΩA.filter (fun φ => emb φ u = x)).card :=
              Finset.card_eq_sum_card_fiberwise
                (fun φ hφ => (Finset.mem_filter.mp hφ).2)
            rw [hfib]
            refine Finset.sum_congr rfl fun x hxA => ?_
            congr 1
            ext φ
            simp only [ΩA, Finset.mem_filter]
            exact ⟨fun ⟨hφΩ, hEq⟩ => ⟨⟨hφΩ, hEq ▸ hxA⟩, hEq⟩,
              fun ⟨⟨hφΩ, _⟩, hEq⟩ => ⟨hφΩ, hEq⟩⟩
      _ = ∑ u : Fin n → Fin 2, ∑ φ ∈ Ω, if emb φ u ∈ A then 1 else 0 := by
            refine Finset.sum_congr rfl fun u _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
      _ = ∑ φ ∈ Ω, ∑ u : Fin n → Fin 2, if emb φ u ∈ A then 1 else 0 := Finset.sum_comm
      _ = ∑ φ ∈ Ω, (Finset.univ.filter (fun u : Fin n → Fin 2 => emb φ u ∈ A)).card := by
            refine Finset.sum_congr rfl fun φ _ => ?_
            rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
  have hsum_le :
      2 ^ n * A.card * (q - 1) ^ n ≤ q ^ n * T 2 n r * (q - 1) ^ n := by
    rw [hdouble]
    calc ∑ φ ∈ Ω, (Finset.univ.filter (fun u : Fin n → Fin 2 => emb φ u ∈ A)).card
        ≤ ∑ _φ ∈ Ω, T 2 n r := Finset.sum_le_sum hemb_bound
      _ = Ω.card * T 2 n r := by rw [Finset.sum_const, smul_eq_mul]
      _ = q ^ n * T 2 n r * (q - 1) ^ n := by rw [hΩ_card]; ring
  have hpos : 0 < (q - 1) ^ n := Nat.pow_pos (by omega)
  exact Nat.le_of_mul_le_mul_right hsum_le hpos

private lemma pow_le_two_pow_mul_fact_choose (n k : ℕ) (hn : 2 * k ≤ n) :
    n ^ k ≤ 2 ^ k * Nat.factorial k * Nat.choose n k := by
  have hprod : n ^ k ≤ ∏ i ∈ Finset.range k, (2 * (n - i)) := by
    calc n ^ k
        = ∏ _i ∈ Finset.range k, n := by rw [Finset.prod_const, Finset.card_range]
      _ ≤ ∏ i ∈ Finset.range k, (2 * (n - i)) := by
          refine Finset.prod_le_prod (fun _ _ => Nat.zero_le _) fun i hi => ?_
          have hik : i < k := Finset.mem_range.mp hi
          omega
  have hrhs : (∏ i ∈ Finset.range k, (2 * (n - i))) =
      2 ^ k * (Nat.choose n k * Nat.factorial k) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range,
      ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose]
    ring
  calc n ^ k
      ≤ ∏ i ∈ Finset.range k, (2 * (n - i)) := hprod
    _ = 2 ^ k * (Nat.choose n k * Nat.factorial k) := hrhs
    _ = 2 ^ k * Nat.factorial k * Nat.choose n k := by ring

end OMA.P_arxiv_2610_32789_R1_H1

open OMA.P_arxiv_2610_32789_R1_H1 in
theorem OMA.solution : OMA.R_arxiv_2610_32789_R1.H1 := by
  intro q hq h hh
  let t : ℕ := h - 1
  have ht : t + 1 = h := by omega
  let k : ℕ := 2 * t + 1
  let K : ℕ := 2 ^ k * Nat.factorial k * C_sun t
  rw [Asymptotics.isBigO_iff]
  refine ⟨(K : ℝ), Filter.eventually_atTop.mpr ⟨max 1 (2 * k), fun n hn => ?_⟩⟩
  have hn1 : 1 ≤ n := le_of_max_le_left hn
  have hnk : 2 * k ≤ n := le_of_max_le_right hn
  have h1 : 2 ^ n * OMA.S_arxiv_2610_32789.T q n (2 * h) ≤
      q ^ n * OMA.S_arxiv_2610_32789.T 2 n (2 * h) :=
    alphabet_restriction q n (2 * h) hq
  have h2 : OMA.S_arxiv_2610_32789.T 2 n (2 * h) * Nat.choose n k ≤
      2 ^ n * (C_sun t * n ^ t) := by
    simpa [ht, k] using T_two_bound n t
  have h3 : n ^ k ≤ 2 ^ k * Nat.factorial k * Nat.choose n k :=
    pow_le_two_pow_mul_fact_choose n k hnk
  have hk_eq : k = t + h := by omega
  have hcomb : (2 ^ n * n ^ t) * (n ^ h * OMA.S_arxiv_2610_32789.T q n (2 * h)) ≤
      (2 ^ n * n ^ t) * (K * q ^ n) := by
    calc (2 ^ n * n ^ t) * (n ^ h * OMA.S_arxiv_2610_32789.T q n (2 * h))
        = n ^ k * (2 ^ n * OMA.S_arxiv_2610_32789.T q n (2 * h)) := by
            rw [hk_eq, pow_add]; ring
      _ ≤ n ^ k * (q ^ n * OMA.S_arxiv_2610_32789.T 2 n (2 * h)) :=
            Nat.mul_le_mul_left _ h1
      _ = q ^ n * (n ^ k * OMA.S_arxiv_2610_32789.T 2 n (2 * h)) := by ring
      _ ≤ q ^ n * ((2 ^ k * Nat.factorial k * Nat.choose n k) *
            OMA.S_arxiv_2610_32789.T 2 n (2 * h)) :=
            Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ h3)
      _ = q ^ n * (2 ^ k * Nat.factorial k) *
            (OMA.S_arxiv_2610_32789.T 2 n (2 * h) * Nat.choose n k) := by ring
      _ ≤ q ^ n * (2 ^ k * Nat.factorial k) * (2 ^ n * (C_sun t * n ^ t)) :=
            Nat.mul_le_mul_left _ h2
      _ = (2 ^ n * n ^ t) * (K * q ^ n) := by
            dsimp [K]; ring
  have hpos_factor : 0 < 2 ^ n * n ^ t :=
    Nat.mul_pos (Nat.pow_pos (by omega)) (Nat.pow_pos (by omega))
  have hnat_bound : n ^ h * OMA.S_arxiv_2610_32789.T q n (2 * h) ≤ K * q ^ n :=
    Nat.le_of_mul_le_mul_left hcomb hpos_factor
  have hreal_bound : (n : ℝ) ^ h * (OMA.S_arxiv_2610_32789.T q n (2 * h) : ℝ) ≤
      (K : ℝ) * (q : ℝ) ^ n := by
    exact_mod_cast hnat_bound
  have hn_pos : (0 : ℝ) < (n : ℝ) ^ h := by positivity
  have hq_nonneg : (0 : ℝ) ≤ (q : ℝ) ^ n / (n : ℝ) ^ h := by positivity
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hq_nonneg, mul_div_assoc']
  exact (le_div_iff₀ hn_pos).mpr (by linarith)
