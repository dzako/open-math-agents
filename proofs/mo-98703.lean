import OMAStatements.S_mo_98703

/-!
# Proof for MathOverflow 98703

Proves both existence of a global maximizer of `emissionLikelihood counts` over
`doublyStochastic ℝ (Fin n)` (by compactness and continuity) and the exact KKT-style
multiplier characterization `0 ≤ α i + β j ∧ counts i j = emissions i j * (α i + β j)`.
The sufficiency direction uses weighted AM-GM; the necessity direction uses directional
derivatives along convex combinations, Birkhoff's theorem, closed-walk nonnegativity
via strong induction on walk length and `List.formPerm`, and Bellman-Ford shortest-path
potentials.
-/

open scoped BigOperators
open Matrix

private lemma isCompact_doublyStochastic (n : ℕ) :
    IsCompact (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
  let box : Set (Matrix (Fin n) (Fin n) ℝ) :=
    Set.pi Set.univ fun _ => Set.pi Set.univ fun _ => Set.Icc (0 : ℝ) 1
  have hbox : IsCompact box := isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_Icc
  have hsub : (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) ⊆ box := by
    intro M hM i _ j _
    exact ⟨nonneg_of_mem_doublyStochastic hM, le_one_of_mem_doublyStochastic hM⟩
  have hclosed : IsClosed (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) := by
    have heq : (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)) =
        ((⋂ (i : Fin n) (j : Fin n), {M : Matrix (Fin n) (Fin n) ℝ | 0 ≤ M i j}) ∩
          (⋂ (i : Fin n), {M : Matrix (Fin n) (Fin n) ℝ | ∑ j, M i j = 1})) ∩
          (⋂ (j : Fin n), {M : Matrix (Fin n) (Fin n) ℝ | ∑ i, M i j = 1}) := by
      ext M
      simp only [SetLike.mem_coe, mem_doublyStochastic_iff_sum, Set.mem_inter_iff, Set.mem_iInter,
        Set.mem_ofPred_eq, and_assoc]
    rw [heq]
    refine IsClosed.inter (IsClosed.inter ?_ ?_) ?_
    · refine isClosed_iInter fun i => isClosed_iInter fun j => ?_
      exact isClosed_le continuous_const ((continuous_apply j).comp (continuous_apply i))
    · refine isClosed_iInter fun i => ?_
      exact isClosed_eq (continuous_finsetSum _ fun j _ =>
        (continuous_apply j).comp (continuous_apply i)) continuous_const
    · refine isClosed_iInter fun j => ?_
      exact isClosed_eq (continuous_finsetSum _ fun i _ =>
        (continuous_apply j).comp (continuous_apply i)) continuous_const
  exact hbox.of_isClosed_subset hclosed hsub

private lemma continuous_emissionLikelihood {n : ℕ} (counts : Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ i j, 0 ≤ counts i j) :
    Continuous (OMA.S_mo_98703.emissionLikelihood counts) := by
  unfold OMA.S_mo_98703.emissionLikelihood
  refine continuous_finsetProd _ fun i _ => continuous_finsetProd _ fun j _ => ?_
  exact (Real.continuous_rpow_const (hc i j)).comp
    ((continuous_apply j).comp (continuous_apply i))

private lemma emissionLikelihood_nonneg {n : ℕ} (counts : Matrix (Fin n) (Fin n) ℝ)
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : ∀ i j, 0 ≤ M i j) :
    0 ≤ OMA.S_mo_98703.emissionLikelihood counts M := by
  unfold OMA.S_mo_98703.emissionLikelihood
  exact Finset.prod_nonneg fun i _ => Finset.prod_nonneg fun j _ =>
    Real.rpow_nonneg (hM i j) _

private lemma sufficiency_dir {n : ℕ} (counts : Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ i j, 0 ≤ counts i j) {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E ∈ doublyStochastic ℝ (Fin n))
    (α β : Fin n → ℝ) (hpos : ∀ i j, 0 ≤ α i + β j)
    (heq : ∀ i j, counts i j = E i j * (α i + β j)) :
    ∀ C ∈ doublyStochastic ℝ (Fin n),
      OMA.S_mo_98703.emissionLikelihood counts C ≤
        OMA.S_mo_98703.emissionLikelihood counts E := by
  intro C hC
  let S : ℝ := ∑ p : Fin n × Fin n, counts p.1 p.2
  by_cases hS : S = 0
  · have hc0 : ∀ i j, counts i j = 0 := fun i j => by
      have hall : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)), counts p.1 p.2 = 0 :=
        (Finset.sum_eq_zero_iff_of_nonneg fun p _ => hc p.1 p.2).mp hS
      exact hall (i, j) (Finset.mem_univ _)
    simp [OMA.S_mo_98703.emissionLikelihood, hc0]
  · have hS_pos : 0 < S :=
      lt_of_le_of_ne (Finset.sum_nonneg fun p _ => hc p.1 p.2) (Ne.symm hS)
    by_cases hzero : ∃ i j, 0 < counts i j ∧ C i j = 0
    · rcases hzero with ⟨i₀, j₀, hci, hC0⟩
      have hLC : OMA.S_mo_98703.emissionLikelihood counts C = 0 := by
        unfold OMA.S_mo_98703.emissionLikelihood
        refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
        refine Finset.prod_eq_zero (Finset.mem_univ j₀) ?_
        rw [hC0]
        exact Real.zero_rpow hci.ne'
      rw [hLC]
      exact emissionLikelihood_nonneg counts (fun i j => nonneg_of_mem_doublyStochastic hE)
    · push Not at hzero
      have hE_pos : ∀ i j, 0 < counts i j → 0 < E i j := fun i j hij => by
        by_contra hle
        have hE0 : E i j = 0 := le_antisymm (not_lt.mp hle) (nonneg_of_mem_doublyStochastic hE)
        have := heq i j
        rw [hE0, zero_mul] at this
        linarith
      let z : Fin n × Fin n → ℝ := fun p =>
        if counts p.1 p.2 = 0 then 1 else C p.1 p.2 / E p.1 p.2
      have hz_nonneg : ∀ p ∈ (Finset.univ : Finset (Fin n × Fin n)), 0 ≤ z p := fun p _ => by
        dsimp [z]
        split_ifs
        · norm_num
        · exact div_nonneg (nonneg_of_mem_doublyStochastic hC) (nonneg_of_mem_doublyStochastic hE)
      have ham := Real.geom_mean_le_arith_mean Finset.univ
        (fun p : Fin n × Fin n => counts p.1 p.2) z
        (fun p _ => hc p.1 p.2) hS_pos hz_nonneg
      have harith_le : ∑ p : Fin n × Fin n, counts p.1 p.2 * z p ≤ S := by
        have hterm : ∀ p : Fin n × Fin n,
            counts p.1 p.2 * z p ≤ (α p.1 + β p.2) * C p.1 p.2 := fun p => by
          dsimp [z]
          split_ifs with h0
          · rw [h0, zero_mul]
            exact mul_nonneg (hpos p.1 p.2) (nonneg_of_mem_doublyStochastic hC)
          · have hEp : 0 < E p.1 p.2 := hE_pos p.1 p.2 (lt_of_le_of_ne (hc p.1 p.2) (Ne.symm h0))
            rw [heq p.1 p.2]
            exact le_of_eq (by field_simp [hEp.ne'])
        have hsum_abC : ∑ p : Fin n × Fin n, (α p.1 + β p.2) * C p.1 p.2 =
            ∑ i, α i + ∑ j, β j := by
          rw [Fintype.sum_prod_type]
          simp only [add_mul, Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum, sum_row_of_mem_doublyStochastic hC i, mul_one]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic hC j, mul_one]
        have hsum_abE : ∑ p : Fin n × Fin n, (α p.1 + β p.2) * E p.1 p.2 =
            ∑ i, α i + ∑ j, β j := by
          rw [Fintype.sum_prod_type]
          simp only [add_mul, Finset.sum_add_distrib]
          congr 1
          · refine Finset.sum_congr rfl fun i _ => ?_
            rw [← Finset.mul_sum, sum_row_of_mem_doublyStochastic hE i, mul_one]
          · rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun j _ => ?_
            rw [← Finset.mul_sum, sum_col_of_mem_doublyStochastic hE j, mul_one]
        have hS_eq : S = ∑ i, α i + ∑ j, β j := by
          dsimp [S]
          rw [← hsum_abE]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [heq p.1 p.2, mul_comm]
        calc ∑ p : Fin n × Fin n, counts p.1 p.2 * z p
            ≤ ∑ p : Fin n × Fin n, (α p.1 + β p.2) * C p.1 p.2 := Finset.sum_le_sum fun p _ => hterm p
          _ = ∑ i, α i + ∑ j, β j := hsum_abC
          _ = S := hS_eq.symm
      have hgm_le_one : ∏ p : Fin n × Fin n, z p ^ counts p.1 p.2 ≤ 1 := by
        have hrpow_le : (∏ p : Fin n × Fin n, z p ^ counts p.1 p.2) ^ S⁻¹ ≤ 1 :=
          ham.trans ((div_le_one hS_pos).mpr harith_le)
        have hprod_nonneg : 0 ≤ ∏ p : Fin n × Fin n, z p ^ counts p.1 p.2 :=
          Finset.prod_nonneg fun p _ => Real.rpow_nonneg (hz_nonneg p (Finset.mem_univ p)) _
        calc ∏ p : Fin n × Fin n, z p ^ counts p.1 p.2
            = ((∏ p : Fin n × Fin n, z p ^ counts p.1 p.2) ^ S⁻¹) ^ S := by
              rw [← Real.rpow_mul hprod_nonneg, inv_mul_cancel₀ hS_pos.ne', Real.rpow_one]
          _ ≤ (1 : ℝ) ^ S := Real.rpow_le_rpow (Real.rpow_nonneg hprod_nonneg _) hrpow_le hS_pos.le
          _ = 1 := Real.one_rpow S
      have hprod_eq : (∏ p : Fin n × Fin n, z p ^ counts p.1 p.2) *
          OMA.S_mo_98703.emissionLikelihood counts E =
          OMA.S_mo_98703.emissionLikelihood counts C := by
        unfold OMA.S_mo_98703.emissionLikelihood
        change (∏ p : Fin n × Fin n, z p ^ counts p.1 p.2) *
            (∏ i, ∏ j, E i j ^ counts i j) =
          ∏ i, ∏ j, C i j ^ counts i j
        rw [← Fintype.prod_prod_type', ← Fintype.prod_prod_type', ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun p _ => ?_
        dsimp [z]
        split_ifs with h0
        · simp [h0]
        · have hEp : 0 < E p.1 p.2 := hE_pos p.1 p.2 (lt_of_le_of_ne (hc p.1 p.2) (Ne.symm h0))
          rw [← Real.mul_rpow (div_nonneg (nonneg_of_mem_doublyStochastic hC) hEp.le) hEp.le,
            div_mul_cancel₀ _ hEp.ne']
      calc OMA.S_mo_98703.emissionLikelihood counts C
          = (∏ p : Fin n × Fin n, z p ^ counts p.1 p.2) *
              OMA.S_mo_98703.emissionLikelihood counts E := hprod_eq.symm
        _ ≤ 1 * OMA.S_mo_98703.emissionLikelihood counts E :=
            mul_le_mul_of_nonneg_right hgm_le_one
              (emissionLikelihood_nonneg counts (fun i j => nonneg_of_mem_doublyStochastic hE))
        _ = OMA.S_mo_98703.emissionLikelihood counts E := one_mul _

private def walkWeight {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : List (Fin n) → ℝ
  | [] => 0
  | [_] => 0
  | a :: b :: t => A a b + walkWeight A (b :: t)

private lemma walkWeight_append {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (L₁ L₂ : List (Fin n)) (x : Fin n) :
    walkWeight A (L₁ ++ x :: L₂) = walkWeight A (L₁ ++ [x]) + walkWeight A (x :: L₂) := by
  induction L₁ with
  | nil => simp [walkWeight]
  | cons a t ih =>
    cases t with
    | nil => simp [walkWeight]
    | cons b t' =>
      change A a b + walkWeight A ((b :: t') ++ x :: L₂) =
        A a b + walkWeight A ((b :: t') ++ [x]) + walkWeight A (x :: L₂)
      rw [ih, add_assoc]

private lemma walkWeight_splice {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (P M Q : List (Fin n)) (x : Fin n) :
    walkWeight A (P ++ x :: M ++ x :: Q) =
      walkWeight A (P ++ x :: Q) + walkWeight A (x :: M ++ [x]) := by
  rw [show P ++ x :: M ++ x :: Q = P ++ x :: (M ++ x :: Q) by simp]
  rw [walkWeight_append A P (M ++ x :: Q) x]
  rw [show x :: (M ++ x :: Q) = (x :: M) ++ x :: Q by rfl]
  rw [walkWeight_append A (x :: M) Q x]
  rw [walkWeight_append A P Q x]
  ring

private lemma list_exists_dup {α : Type*} : ∀ l : List α, ¬ l.Nodup →
    ∃ P M Q : List α, ∃ a : α, l = P ++ a :: M ++ [a] ++ Q := by
  intro l hl
  induction l with
  | nil => simp at hl
  | cons x t ih =>
    rw [List.nodup_cons] at hl
    by_cases hmem : x ∈ t
    · obtain ⟨M, Q, rfl⟩ := List.mem_iff_append.mp hmem
      exact ⟨[], M, Q, x, by simp⟩
    · have ht : ¬ t.Nodup := fun hn => hl ⟨hmem, hn⟩
      obtain ⟨P, M, Q, a, rfl⟩ := ih ht
      exact ⟨x :: P, M, Q, a, by simp [List.append_assoc]⟩

private lemma walkWeight_nodup_cycle {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i, A i i = 0) :
    ∀ (u : List (Fin n)) (hne : u ≠ []), u.Nodup →
      walkWeight A (u ++ [u.head hne]) = ∑ i : Fin n, A i (u.formPerm i) := by
  intro u hne hnodup
  have hsum_sub : ∀ q r : List (Fin n), r ≠ [] → q ++ r = u →
      walkWeight A (r ++ [u.head hne]) = (r.map fun i => A i (u.formPerm i)).sum := by
    intro q r
    induction r generalizing q with
    | nil => intro h; exact False.elim (h rfl)
    | cons a r' ih =>
      intro _ hqr
      cases r' with
      | nil =>
        have hlast : a = u.getLast hne := by
          have := congrArg (fun l : List (Fin n) => l.getLast?) hqr
          rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_singleton,
            List.getLast?_eq_some_getLast hne] at this
          exact Option.some.inj this
        have hform : u.formPerm a = u.head hne := by
          rcases u with _ | ⟨y, ys⟩
          · exact False.elim (hne rfl)
          · rw [hlast]
            exact List.formPerm_apply_getLast y ys
        simp [walkWeight, hform]
      | cons b r'' =>
        have ih' := ih (q ++ [a]) (by simp) (by simpa [List.append_assoc] using hqr)
        have ha_len : q.length + 1 < u.length := by
          have := congrArg List.length hqr
          simp at this
          omega
        have hua : u[q.length] = a := by
          have := congrArg (fun l : List (Fin n) => l[q.length]?) hqr
          simp only [List.getElem?_append_right (le_refl _), Nat.sub_self,
            List.getElem?_cons_zero] at this
          rw [List.getElem?_eq_getElem (by omega)] at this
          exact Option.some.inj this |>.symm
        have hub : u[q.length + 1] = b := by
          have := congrArg (fun l : List (Fin n) => l[q.length + 1]?) hqr
          simp only [List.getElem?_append_right (by omega : q.length ≤ q.length + 1)] at this
          rw [show q.length + 1 - q.length = 1 by omega] at this
          simp only [List.getElem?_cons_succ, List.getElem?_cons_zero] at this
          rw [List.getElem?_eq_getElem ha_len] at this
          exact Option.some.inj this |>.symm
        have hform : u.formPerm a = b := by
          rw [← hua, ← hub]
          exact List.formPerm_apply_lt_getElem u hnodup q.length ha_len
        change A a b + walkWeight A ((b :: r'') ++ [u.head hne]) = _
        rw [ih']
        simp only [List.map_cons, List.sum_cons, hform]
  have h1 := hsum_sub [] u hne rfl
  rw [h1]
  have hnodup_map : (u.map (fun i => A i (u.formPerm i))).sum =
      ∑ i ∈ u.toFinset, A i (u.formPerm i) := by
    rw [List.sum_toFinset _ hnodup]
  rw [hnodup_map]
  refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi => ?_
  have hnot : i ∉ u := by simpa [List.mem_toFinset] using hi
  rw [List.formPerm_apply_of_notMem hnot, hdiag i]

private lemma walkWeight_closed_nonneg {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i, A i i = 0)
    (hA_cyc : ∀ σ : Equiv.Perm (Fin n), 0 ≤ ∑ i : Fin n, A i (σ i)) :
    ∀ (m : ℕ) (L : List (Fin n)), L.length ≤ m → 2 ≤ L.length → L.head? = L.getLast? →
      0 ≤ walkWeight A L := by
  intro m
  induction m with
  | zero =>
    intro L hm h2
    omega
  | succ m ih =>
    intro L hm h2 hclosed
    rcases L with _ | ⟨x, t⟩
    · simp at h2
    have hne_L : x :: t ≠ [] := by simp
    let u : List (Fin n) := (x :: t).dropLast
    have hu_len : u.length + 1 = (x :: t).length := by
      dsimp [u]
      rw [List.length_dropLast]
      simp
    have hx_last : (x :: t).getLast hne_L = x := by
      have h1 : some x = (x :: t).head? := rfl
      rw [hclosed, List.getLast?_eq_some_getLast hne_L] at h1
      exact (Option.some.inj h1).symm
    have hL_eq : x :: t = u ++ [x] := by
      dsimp [u]
      conv_lhs => rw [← List.dropLast_append_getLast (l := x :: t) hne_L]
      rw [hx_last]
    have hu_ne : u ≠ [] := by
      intro hu0
      rw [hu0, List.length_nil] at hu_len
      have h2' := h2
      simp only [List.length_cons] at hu_len h2'
      omega
    have hu_head : u.head hu_ne = x := by
      have h0 : (x :: t).head hne_L = x := rfl
      rcases u with _ | ⟨y, ys⟩
      · exact False.elim (hu_ne rfl)
      · have h1 := congrArg List.head? hL_eq
        simp at h1
        exact h1.symm
    by_cases hnodup : u.Nodup
    · rw [hL_eq, ← hu_head, walkWeight_nodup_cycle A hdiag u hu_ne hnodup]
      exact hA_cyc u.formPerm
    · obtain ⟨P, M, Q, a, hu_split⟩ := list_exists_dup u hnodup
      have hL_split : x :: t = P ++ a :: M ++ a :: (Q ++ [x]) := by
        rw [hL_eq, hu_split]
        simp [List.append_assoc]
      rw [hL_split, walkWeight_splice A P M (Q ++ [x]) a]
      let L_rem := P ++ a :: (Q ++ [x])
      let L_cyc := a :: M ++ [a]
      have hrem_closed : L_rem.head? = L_rem.getLast? := by
        have hrem_eq : L_rem = (P ++ a :: Q) ++ [x] := by simp [L_rem]
        have hrem_last : L_rem.getLast? = some x := by
          rw [hrem_eq, List.getLast?_append_of_ne_nil _ (by simp)]
          simp
        rw [hrem_last]
        cases P with
        | nil =>
          have hxa : x = a := by
            have h1 := congrArg List.head? hL_split
            simp at h1
            exact h1
          simp [L_rem, hxa]
        | cons y P' =>
          have hyx : y = x := by
            have h1 := congrArg List.head? hL_split
            simp at h1
            exact h1.symm
          simp [L_rem, hyx]
      have hcyc_closed : L_cyc.head? = L_cyc.getLast? := by
        have hcyc_eq : L_cyc = (a :: M) ++ [a] := by simp [L_cyc]
        rw [hcyc_eq, List.getLast?_append_of_ne_nil _ (by simp)]
        simp
      have hrem_len : L_rem.length ≤ m := by
        have hlen_eq := congrArg List.length hL_split
        dsimp [L_rem] at *
        simp at hlen_eq ⊢
        omega
      have hcyc_len : L_cyc.length ≤ m := by
        have hlen_eq := congrArg List.length hL_split
        dsimp [L_cyc] at *
        simp at hlen_eq ⊢
        omega
      have h1 := ih L_rem hrem_len (by simp [L_rem]; omega) hrem_closed
      have h2' := ih L_cyc hcyc_len (by simp [L_cyc]) hcyc_closed
      linarith

private noncomputable def bellmanDP {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    ℕ → Fin n → ℝ
  | 0, _ => 0
  | k + 1, j => min (bellmanDP A k j)
      (Finset.univ.inf' Finset.univ_nonempty fun i => bellmanDP A k i + A i j)

private lemma bellmanDP_le_walkWeight_bounded {n : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (L : List (Fin n)) (j : Fin n),
      1 ≤ L.length → L.length ≤ k + 1 → L.getLast? = some j →
      bellmanDP A k j ≤ walkWeight A L := by
  intro k
  induction k with
  | zero =>
    intro L j h1 hle _
    have hlen1 : L.length = 1 := by omega
    rcases L with _ | ⟨x, t⟩
    · simp at hlen1
    · cases t with
      | nil => simp [bellmanDP, walkWeight]
      | cons _ _ => simp at hlen1
  | succ k ih =>
    intro L j h1 hle hlast
    by_cases hshort : L.length ≤ k + 1
    · exact (min_le_left _ _).trans (ih L j h1 hshort hlast)
    · have hlen2 : 2 ≤ L.length := by omega
      have hne : L ≠ [] := by intro h; rw [h] at hlen2; simp at hlen2
      let u := L.dropLast
      have hu_ne : u ≠ [] := by
        intro h0
        have hlen_eq : L.length = u.length + 1 := by simp [u]; omega
        simp [h0] at hlen_eq
        omega
      let i := u.getLast hu_ne
      have hL_eq : L = u ++ [j] := by
        have hj : L.getLast hne = j := by
          rw [List.getLast?_eq_some_getLast hne] at hlast
          exact Option.some.inj hlast
        conv_lhs => rw [← List.dropLast_append_getLast hne, hj]
      have hu_split : u = u.dropLast ++ [i] :=
        (List.dropLast_append_getLast hu_ne).symm
      have hL_split : L = u.dropLast ++ i :: [j] := by
        rw [hL_eq]
        nth_rw 1 [hu_split]
        rw [List.append_assoc]
        rfl
      have hweight : walkWeight A L = walkWeight A u + A i j := by
        conv_lhs => rw [hL_split, walkWeight_append A u.dropLast [j] i]
        rw [← hu_split]
        simp [walkWeight]
      have hu_len : 1 ≤ u.length ∧ u.length ≤ k + 1 := by
        have := congrArg List.length hL_eq
        simp at this
        omega
      have hu_last : u.getLast? = some i := List.getLast?_eq_some_getLast hu_ne
      have ihu := ih u i hu_len.1 hu_len.2 hu_last
      calc bellmanDP A (k + 1) j
          ≤ Finset.univ.inf' Finset.univ_nonempty (fun r => bellmanDP A k r + A r j) :=
            min_le_right _ _
        _ ≤ bellmanDP A k i + A i j := Finset.inf'_le _ (Finset.mem_univ i)
        _ ≤ walkWeight A u + A i j := by linarith
        _ = walkWeight A L := hweight.symm

private lemma bellmanDP_attained {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ) :
    ∀ (k : ℕ) (j : Fin n),
      ∃ L : List (Fin n), 1 ≤ L.length ∧ L.getLast? = some j ∧ walkWeight A L = bellmanDP A k j := by
  intro k
  induction k with
  | zero =>
    intro j
    exact ⟨[j], by simp, by simp, by simp [bellmanDP, walkWeight]⟩
  | succ k ih =>
    intro j
    simp only [bellmanDP]
    rcases le_total (bellmanDP A k j)
        (Finset.univ.inf' Finset.univ_nonempty fun i => bellmanDP A k i + A i j) with hle | hle
    · rw [min_eq_left hle]
      exact ih j
    · rw [min_eq_right hle]
      obtain ⟨i, -, hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
        (fun i => bellmanDP A k i + A i j)
      rw [hi]
      obtain ⟨L, hL1, hLlast, hLw⟩ := ih i
      refine ⟨L ++ [j], by simp, by simp, ?_⟩
      have hne : L ≠ [] := by intro h; rw [h] at hL1; simp at hL1
      have hLi : L.getLast hne = i := by
        rw [List.getLast?_eq_some_getLast hne] at hLlast
        exact Option.some.inj hLlast
      have hL_split : L ++ [j] = L.dropLast ++ i :: [j] := by
        conv_lhs => rw [← List.dropLast_append_getLast hne, hLi, List.append_assoc]
        rfl
      rw [hL_split, walkWeight_append A L.dropLast [j] i]
      have hL_eq : L.dropLast ++ [i] = L := by
        rw [← hLi]
        exact List.dropLast_append_getLast hne
      rw [hL_eq, hLw]
      simp [walkWeight]

private lemma bellmanDP_le_walkWeight_all {n : ℕ} [NeZero n] (A : Matrix (Fin n) (Fin n) ℝ)
    (hdiag : ∀ i, A i i = 0)
    (hA_cyc : ∀ σ : Equiv.Perm (Fin n), 0 ≤ ∑ i : Fin n, A i (σ i)) :
    ∀ (m : ℕ) (L : List (Fin n)) (j : Fin n),
      L.length ≤ m → 1 ≤ L.length → L.getLast? = some j →
      bellmanDP A n j ≤ walkWeight A L := by
  intro m
  induction m with
  | zero =>
    intro L _ hm h1
    omega
  | succ m ih =>
    intro L j hm h1 hlast
    by_cases hshort : L.length ≤ n + 1
    · exact bellmanDP_le_walkWeight_bounded A n L j h1 hshort hlast
    · have hnodup : ¬ L.Nodup := by
        intro hnd
        have := hnd.length_le_card
        rw [Fintype.card_fin] at this
        omega
      obtain ⟨P, M, Q, a, hL_split⟩ := list_exists_dup L hnodup
      let L' := P ++ a :: Q
      let L_cyc := a :: M ++ [a]
      have hL_splice : walkWeight A L = walkWeight A L' + walkWeight A L_cyc := by
        have : L = P ++ a :: M ++ a :: Q := by simpa [List.append_assoc] using hL_split
        rw [this, walkWeight_splice]
      have hL'_last : L'.getLast? = some j := by
        have hlast' := hlast
        rw [hL_split] at hlast'
        cases Q with
        | nil =>
          have hL_eq : P ++ a :: M ++ [a] ++ [] = (P ++ a :: M) ++ [a] := by simp
          have hL'_eq : L' = P ++ [a] := by simp [L']
          rw [hL_eq, List.getLast?_append_of_ne_nil _ (by simp)] at hlast'
          rw [hL'_eq, List.getLast?_append_of_ne_nil _ (by simp)]
          exact hlast'
        | cons q Q' =>
          have hL_eq : P ++ a :: M ++ [a] ++ q :: Q' = (P ++ a :: M ++ [a]) ++ q :: Q' := by simp
          have hL'_eq : L' = (P ++ [a]) ++ q :: Q' := by simp [L']
          rw [hL_eq, List.getLast?_append_of_ne_nil _ (by simp)] at hlast'
          rw [hL'_eq, List.getLast?_append_of_ne_nil _ (by simp)]
          exact hlast'
      have hL'_len : L'.length ≤ m := by
        have := congrArg List.length hL_split
        dsimp [L'] at *
        simp at this ⊢
        omega
      have hcyc_nonneg : 0 ≤ walkWeight A L_cyc :=
        walkWeight_closed_nonneg A hdiag hA_cyc L_cyc.length L_cyc le_rfl
          (by simp [L_cyc])
          (by have hcyc_eq : L_cyc = (a :: M) ++ [a] := by simp [L_cyc]
              rw [hcyc_eq, List.getLast?_append_of_ne_nil _ (by simp)]; simp)
      have ih' := ih L' j hL'_len (by simp [L']; omega) hL'_last
      linarith

private lemma necessity_dir {n : ℕ} (counts : Matrix (Fin n) (Fin n) ℝ)
    (hc : ∀ i j, 0 ≤ counts i j) {E : Matrix (Fin n) (Fin n) ℝ}
    (hE : E ∈ doublyStochastic ℝ (Fin n))
    (hmax : ∀ C ∈ doublyStochastic ℝ (Fin n),
      OMA.S_mo_98703.emissionLikelihood counts C ≤
        OMA.S_mo_98703.emissionLikelihood counts E) :
    ∃ α β : Fin n → ℝ, ∀ i j,
      0 ≤ α i + β j ∧ counts i j = E i j * (α i + β j) := by
  by_cases hn : n = 0
  · subst hn
    exact ⟨fun i => i.elim0, fun j => j.elim0, fun i => i.elim0⟩
  have : NeZero n := ⟨hn⟩
  have hn_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  let J : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun _ _ => (n : ℝ)⁻¹
  have hJ_mem : J ∈ doublyStochastic ℝ (Fin n) := by
    rw [mem_doublyStochastic_iff_sum]
    refine ⟨fun _ _ => ?_, fun _ => ?_, fun _ => ?_⟩
    · exact inv_nonneg.mpr hn_pos.le
    · simp [J, hn_pos.ne']
    · simp [J, hn_pos.ne']
  have hLJ_pos : 0 < OMA.S_mo_98703.emissionLikelihood counts J := by
    unfold OMA.S_mo_98703.emissionLikelihood
    exact Finset.prod_pos fun _ _ => Finset.prod_pos fun _ _ =>
      Real.rpow_pos_of_pos (inv_pos.mpr hn_pos) _
  have hLE_pos : 0 < OMA.S_mo_98703.emissionLikelihood counts E :=
    lt_of_lt_of_le hLJ_pos (hmax J hJ_mem)
  have hE_pos_of_c : ∀ i j, counts i j ≠ 0 → 0 < E i j := fun i j hij => by
    by_contra hle
    have hE0 : E i j = 0 := le_antisymm (not_lt.mp hle) (nonneg_of_mem_doublyStochastic hE)
    have hLE0 : OMA.S_mo_98703.emissionLikelihood counts E = 0 := by
      unfold OMA.S_mo_98703.emissionLikelihood
      refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
      refine Finset.prod_eq_zero (Finset.mem_univ j) ?_
      rw [hE0]
      exact Real.zero_rpow hij
    linarith
  let W : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j =>
    if E i j = 0 then 0 else counts i j / E i j
  have hW_nonneg : ∀ i j, 0 ≤ W i j := fun i j => by
    dsimp [W]
    split_ifs
    · exact le_rfl
    · exact div_nonneg (hc i j) (nonneg_of_mem_doublyStochastic hE)
  have hEW_eq : ∀ i j, E i j * W i j = counts i j := fun i j => by
    dsimp [W]
    split_ifs with h0
    · by_contra hne
      have := hE_pos_of_c i j (fun h => hne (by simp [h, h0]))
      linarith
    · exact mul_div_cancel₀ _ h0
  have hlin_max : ∀ C ∈ doublyStochastic ℝ (Fin n),
      ∑ i, ∑ j, W i j * C i j ≤ ∑ i, ∑ j, W i j * E i j := by
    intro C hC
    let γ : ℝ → Matrix (Fin n) (Fin n) ℝ := fun t => (1 - t) • E + t • C
    let g : ℝ → ℝ := fun t => ∑ i : Fin n, ∑ j : Fin n, counts i j * Real.log (γ t i j)
    have hγ_pos : ∀ i j, counts i j ≠ 0 → ∀ t ∈ Set.Ico (0 : ℝ) 1, 0 < γ t i j := by
      intro i j hij t ht
      have hEp : 0 < E i j := hE_pos_of_c i j hij
      have hCp : 0 ≤ C i j := nonneg_of_mem_doublyStochastic hC
      dsimp [γ]
      have h1 : 0 < (1 - t) * E i j := mul_pos (sub_pos.mpr ht.2) hEp
      have h2 : 0 ≤ t * C i j := mul_nonneg ht.1 hCp
      linarith
    have h_exp : ∀ t ∈ Set.Ico (0 : ℝ) 1,
        Real.exp (g t) = OMA.S_mo_98703.emissionLikelihood counts (γ t) := by
      intro t ht
      unfold OMA.S_mo_98703.emissionLikelihood g
      simp only [Real.exp_sum]
      refine Finset.prod_congr rfl fun i _ => Finset.prod_congr rfl fun j _ => ?_
      by_cases h0 : counts i j = 0
      · simp [h0]
      · have hp := hγ_pos i j h0 t ht
        rw [mul_comm]
        exact (Real.rpow_def_of_pos hp (counts i j)).symm
    have hg_le : ∀ t ∈ Set.Ico (0 : ℝ) 1, g t ≤ g 0 := by
      intro t ht
      have hγ_mem : γ t ∈ doublyStochastic ℝ (Fin n) :=
        convex_doublyStochastic hE hC (sub_nonneg.mpr ht.2.le) ht.1 (by ring)
      rw [← Real.exp_le_exp, h_exp t ht, h_exp 0 ⟨le_rfl, zero_lt_one⟩]
      simpa [γ] using hmax (γ t) hγ_mem
    have hderiv : HasDerivAt g (∑ i : Fin n, ∑ j : Fin n, W i j * (C i j - E i j)) 0 := by
      have hterm : ∀ i j : Fin n,
          HasDerivAt (fun t => counts i j * Real.log (γ t i j)) (W i j * (C i j - E i j)) 0 := by
        intro i j
        by_cases h0 : counts i j = 0
        · have hW0 : W i j = 0 := by simp [W, h0]
          simp [h0, hW0, hasDerivAt_const]
        · have hEp : 0 < E i j := hE_pos_of_c i j h0
          have hlin : HasDerivAt (fun t : ℝ => γ t i j) (C i j - E i j) 0 := by
            have hd := (((hasDerivAt_const 0 (1 : ℝ)).fun_sub (hasDerivAt_id' 0)).mul_const (E i j)).fun_add
              ((hasDerivAt_id' 0).mul_const (C i j))
            have hd' : HasDerivAt (fun t : ℝ => γ t i j) ((0 - 1) * E i j + 1 * C i j) 0 := by
              simpa [γ] using hd
            exact hd'.congr_deriv (by ring)
          have hγ0 : γ 0 i j = E i j := by simp [γ]
          have hlog : HasDerivAt (fun t => Real.log (γ t i j)) ((C i j - E i j) / E i j) 0 := by
            simpa [hγ0] using hlin.log (by rw [hγ0]; exact hEp.ne')
          have hmul := hlog.const_mul (counts i j)
          refine hmul.congr_deriv ?_
          have hW : W i j = counts i j / E i j := by simp [W, hEp.ne']
          rw [hW]
          ring
      convert HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j _ => hterm i j
    have hslope := hderiv.tendsto_slope_zero_right
    have hle_zero : (∑ i : Fin n, ∑ j : Fin n, W i j * (C i j - E i j)) ≤ 0 := by
      refine le_of_tendsto hslope ?_
      filter_upwards [Ioo_mem_nhdsGT (zero_lt_one : (0 : ℝ) < 1)] with t ht
      rw [smul_eq_mul, zero_add]
      exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr ht.1.le)
        (sub_nonpos.mpr (hg_le t ⟨ht.1.le, ht.2⟩))
    calc ∑ i, ∑ j, W i j * C i j
        = ∑ i, ∑ j, W i j * E i j + ∑ i, ∑ j, W i j * (C i j - E i j) := by
          simp only [← Finset.sum_add_distrib, ← mul_add, add_sub_cancel]
      _ ≤ ∑ i, ∑ j, W i j * E i j := by linarith
  obtain ⟨w, hw_nonneg, hw_sum, hw_eq⟩ := exists_eq_sum_perm_of_mem_doublyStochastic hE
  have hsum_WE : ∑ i, ∑ j, W i j * E i j = ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, W i (σ i) := by
    have hE_entry : ∀ i j, E i j = ∑ σ : Equiv.Perm (Fin n), w σ * (σ.permMatrix ℝ i j) := by
      intro i j
      rw [← hw_eq]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
    simp_rw [hE_entry, Finset.mul_sum]
    have hrow : ∀ i : Fin n,
        ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), W i j * (w σ * σ.permMatrix ℝ i j) =
          ∑ σ : Equiv.Perm (Fin n), w σ * W i (σ i) := by
      intro i
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp_rw [← mul_assoc, mul_comm (W i _) (w σ), mul_assoc]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_eq_single (σ i)]
      · simp
      · intro j _ hj
        simp [hj.symm]
      · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
    simp_rw [hrow]
    exact Finset.sum_comm
  have hperm_le : ∀ τ : Equiv.Perm (Fin n), ∑ i, W i (τ i) ≤ ∑ i, ∑ j, W i j * E i j := by
    intro τ
    have hmem : τ.permMatrix ℝ ∈ doublyStochastic ℝ (Fin n) := permMatrix_mem_doublyStochastic
    have hle := hlin_max (τ.permMatrix ℝ) hmem
    refine le_trans ?_ hle
    refine le_of_eq ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_eq_single (τ i)]
    · simp
    · intro j _ hj
      simp [hj.symm]
    · intro hmem; exact False.elim (hmem (Finset.mem_univ _))
  obtain ⟨σ₀, -, hσ₀_pos⟩ : ∃ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))), (0 : ℝ) < w σ := by
    by_contra! hle
    have h0 : ∑ σ : Equiv.Perm (Fin n), w σ ≤ 0 :=
      Finset.sum_nonpos fun σ _ => hle σ (Finset.mem_univ σ)
    linarith [hw_sum]
  have hσ₀_max : ∑ i, W i (σ₀ i) = ∑ i, ∑ j, W i j * E i j := by
    by_contra hne
    have hlt : ∑ i, W i (σ₀ i) < ∑ i, ∑ j, W i j * E i j :=
      lt_of_le_of_ne (hperm_le σ₀) hne
    have hstrict : ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, W i (σ i) <
        ∑ σ : Equiv.Perm (Fin n), w σ * ∑ i, ∑ j, W i j * E i j := by
      refine Finset.sum_lt_sum (fun σ _ => mul_le_mul_of_nonneg_left (hperm_le σ) (hw_nonneg σ)) ?_
      exact ⟨σ₀, Finset.mem_univ _, mul_lt_mul_of_pos_left hlt hσ₀_pos⟩
    rw [← Finset.sum_mul, hw_sum, one_mul, ← hsum_WE] at hstrict
    exact lt_irrefl _ hstrict
  have hσ₀_opt : ∀ τ : Equiv.Perm (Fin n), ∑ i, W i (τ i) ≤ ∑ i, W i (σ₀ i) := by
    intro τ
    rw [hσ₀_max]
    exact hperm_le τ
  let A : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j => W i (σ₀ i) - W i (σ₀ j)
  have hA_diag : ∀ i, A i i = 0 := fun i => by simp [A]
  have hA_cyc : ∀ τ : Equiv.Perm (Fin n), 0 ≤ ∑ i : Fin n, A i (τ i) := fun τ => by
    simp only [A, Matrix.of_apply, Finset.sum_sub_distrib]
    have hτ := hσ₀_opt (τ.trans σ₀)
    simp only [Equiv.trans_apply] at hτ
    linarith
  let p : Fin n → ℝ := bellmanDP A n
  have hp_tri : ∀ i j : Fin n, p j ≤ p i + A i j := fun i j => by
    obtain ⟨L, hL1, hLlast, hLw⟩ := bellmanDP_attained A n i
    have hne : L ≠ [] := by intro h; rw [h] at hL1; simp at hL1
    have hLi : L.getLast hne = i := by
      rw [List.getLast?_eq_some_getLast hne] at hLlast
      exact Option.some.inj hLlast
    have hL_split : L ++ [j] = L.dropLast ++ i :: [j] := by
      conv_lhs => rw [← List.dropLast_append_getLast hne, hLi, List.append_assoc]
      rfl
    have hwt : walkWeight A (L ++ [j]) = p i + A i j := by
      rw [hL_split, walkWeight_append A L.dropLast [j] i]
      have hL_eq : L.dropLast ++ [i] = L := by
        rw [← hLi]
        exact List.dropLast_append_getLast hne
      rw [hL_eq, hLw]
      simp [walkWeight, p]
    calc p j = bellmanDP A n j := rfl
      _ ≤ walkWeight A (L ++ [j]) :=
        bellmanDP_le_walkWeight_all A hA_diag hA_cyc (L ++ [j]).length (L ++ [j]) j
          le_rfl (by simp) (by simp)
      _ = p i + A i j := hwt
  let α : Fin n → ℝ := fun i => W i (σ₀ i) + p i
  let β : Fin n → ℝ := fun k => -p (σ₀.symm k)
  have hW_le : ∀ i k : Fin n, W i k ≤ α i + β k := fun i k => by
    let j := σ₀.symm k
    have hjk : σ₀ j = k := σ₀.apply_symm_apply k
    have htri := hp_tri i j
    dsimp [A, α, β] at htri ⊢
    rw [hjk] at htri
    linarith
  have hsum_ab_eq : ∑ i, α i + ∑ k, β k = ∑ i, ∑ j, W i j * E i j := by
    have hβ : ∑ k : Fin n, β k = -∑ j : Fin n, p j := by
      rw [← Finset.sum_neg_distrib]
      exact Equiv.sum_comp σ₀.symm (fun j => -p j)
    have hα : ∑ i : Fin n, α i = ∑ i, W i (σ₀ i) + ∑ i, p i := Finset.sum_add_distrib
    rw [hα, hβ, add_neg_cancel_right, hσ₀_max]
  have hslack_sum : ∑ i : Fin n, ∑ j : Fin n, E i j * (α i + β j - W i j) = 0 := by
    have h1 : ∑ i : Fin n, ∑ j : Fin n, E i j * (α i + β j) = ∑ i, α i + ∑ j, β j := by
      simp only [mul_add, Finset.sum_add_distrib]
      congr 1
      · refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.sum_mul, sum_row_of_mem_doublyStochastic hE i, one_mul]
      · rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← Finset.sum_mul, sum_col_of_mem_doublyStochastic hE j, one_mul]
    have h2 : ∑ i : Fin n, ∑ j : Fin n, E i j * W i j = ∑ i, ∑ j, W i j * E i j := by
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_comm _ _
    simp only [mul_sub, Finset.sum_sub_distrib, h1, h2, hsum_ab_eq, sub_self]
  have hslack_nonneg : ∀ i j : Fin n, 0 ≤ E i j * (α i + β j - W i j) := fun i j =>
    mul_nonneg (nonneg_of_mem_doublyStochastic hE) (sub_nonneg.mpr (hW_le i j))
  have hslack_zero : ∀ i j : Fin n, E i j * (α i + β j - W i j) = 0 := fun i j => by
    have hrow : ∀ i ∈ Finset.univ, (∑ j : Fin n, E i j * (α i + β j - W i j)) = 0 :=
      (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
        Finset.sum_nonneg fun j _ => hslack_nonneg i j).mp hslack_sum
    exact (Finset.sum_eq_zero_iff_of_nonneg fun j _ => hslack_nonneg i j).mp
      (hrow i (Finset.mem_univ i)) j (Finset.mem_univ j)
  refine ⟨α, β, fun i j => ⟨(hW_nonneg i j).trans (hW_le i j), ?_⟩⟩
  have h0 := hslack_zero i j
  rw [mul_sub, hEW_eq i j, sub_eq_zero] at h0
  exact h0.symm

/-- Existence and KKT multiplier characterization of the doubly-stochastic emission
maximum-likelihood estimate. -/
theorem OMA.solution : type_of% @OMA.S_mo_98703.main := by
  intro n counts hc
  refine ⟨?_, ?_⟩
  · have hcomp := isCompact_doublyStochastic n
    have hne : (doublyStochastic ℝ (Fin n) : Set (Matrix (Fin n) (Fin n) ℝ)).Nonempty :=
      ⟨1, (doublyStochastic ℝ (Fin n)).one_mem⟩
    have hcont : ContinuousOn (OMA.S_mo_98703.emissionLikelihood counts)
        (doublyStochastic ℝ (Fin n)) :=
      (continuous_emissionLikelihood counts hc).continuousOn
    obtain ⟨E, hE, hmax⟩ := hcomp.exists_isMaxOn hne hcont
    exact ⟨E, hE, fun C hC => hmax hC⟩
  · intro E hE
    constructor
    · exact necessity_dir counts hc hE
    · rintro ⟨α, β, hαβ⟩
      exact sufficiency_dir counts hc hE α β (fun i j => (hαβ i j).1) (fun i j => (hαβ i j).2)
