import FormalConjectures.ErdosProblems.«1026»

open Filter Finset

theorem OMA.solution : type_of% @Erdos1026.erdos_1026.variants.hanani := by
  classical
  have hf : ∀ {n : ℕ} (x : Fin n → ℝ) (k : ℕ) (U : Finset (Fin n)),
      2 * U.card ≤ k * (k + 3) → ∃ W : Fin k → Finset (Fin n),
        (∀ j, MonotoneOn x (W j : Set (Fin n)) ∨ AntitoneOn x (W j : Set (Fin n))) ∧
        (Pairwise fun i j => Disjoint (W i) (W j)) ∧ univ.biUnion W = U := by
    intro n x k
    induction k with
    | zero =>
      intro U h
      exact ⟨fun j => j.elim0, fun j => j.elim0, fun j => j.elim0,
        by simp [card_eq_zero.1 (by omega : U.card = 0)]⟩
    | succ k ih =>
      intro U hcard
      by_cases hl : ∃ S ⊆ U, MonotoneOn x (S : Set (Fin n)) ∧ k + 2 ≤ S.card
      · obtain ⟨T, htu, tm, tc⟩ := hl
        obtain ⟨S, hst, sc⟩ := exists_subset_card_eq tc
        have hsu : S ⊆ U := hst.trans htu
        have := card_sdiff_add_card_eq_card hsu
        obtain ⟨V, vm, vd, vc⟩ := ih (U \ S) (by nlinarith)
        have vp (j : Fin k) : Disjoint S (V j) := disjoint_left.2 fun a ha hV =>
          (mem_sdiff.1 (vc ▸ mem_biUnion.2 ⟨j, mem_univ _, hV⟩)).2 ha
        refine ⟨Fin.cases S V, Fin.cases (.inl (tm.mono hst)) vm, fun a b hab => ?_, ?_⟩
        · refine Fin.cases (Fin.cases (fun h => (h rfl).elim) (fun j _ => vp j) b)
            (fun i => Fin.cases (fun _ => (vp i).symm)
              (fun j h => vd fun e => h (congrArg Fin.succ e)) b) a hab
        · ext a
          have hm : (∃ j, a ∈ V j) ↔ a ∈ U \ S := by simp [← vc]
          simp only [mem_biUnion, mem_univ, true_and, Fin.exists_fin_succ,
            Fin.cases_zero, Fin.cases_succ, hm]
          exact ⟨fun h => h.elim (fun s => hsu s) fun r => (mem_sdiff.1 r).1,
            fun ha => (em (a ∈ S)).imp_right fun h => mem_sdiff.2 ⟨ha, h⟩⟩
      · let ch (i : Fin n) := U.powerset.filter fun (S : Finset (Fin n)) =>
          MonotoneOn x (S : Set (Fin n)) ∧ i ∈ S ∧ ∀ j ∈ S, j ≤ i
        let ht (i : Fin n) := (ch i).sup card
        have h1 (i : Fin n) (hi : i ∈ U) : ({i} : Finset (Fin n)) ∈ ch i :=
          mem_filter.2 ⟨mem_powerset.2 (singleton_subset_iff.2 hi), by simp [MonotoneOn]⟩
        have hstep {i j : Fin n} (hi : i ∈ U) (hj : j ∈ U) (hij : i < j) (hxy : x i ≤ x j) :
            ht i < ht j := by
          obtain ⟨S, hS, hc⟩ := exists_mem_eq_sup (ch i) ⟨{i}, h1 i hi⟩ card
          obtain ⟨hsu, hmo, hi3, hto⟩ := mem_filter.1 hS
          have hi2 : insert j S ∈ ch j := mem_filter.2
            ⟨mem_powerset.2 (insert_subset hj (mem_powerset.1 hsu)),
             fun a ha b hb hab => by
               rcases mem_insert.1 ha with rfl | haS <;> rcases mem_insert.1 hb with rfl | hbS
               · rfl
               · exact ((not_lt_of_ge hab) ((hto b hbS).trans_lt hij)).elim
               · exact (hmo haS hi3 (hto a haS)).trans hxy
               · exact hmo haS hbS hab,
             mem_insert_self _ _,
             fun a ha => (mem_insert.1 ha).elim (· ▸ le_rfl) fun haS => (hto a haS).trans hij.le⟩
          have hle := le_sup (f := card) hi2
          rw [card_insert_of_notMem fun h => not_le_of_gt hij (hto j h), ← hc] at hle
          exact hle
        refine ⟨fun j : Fin (k + 1) => U.filter (ht · = j.val + 1),
          fun j => .inr fun a ha b hb hab => ?_,
          fun i j hij => disjoint_left.2 fun a hai haj =>
            hij (Fin.ext (by have := (mem_filter.1 hai).2; have := (mem_filter.1 haj).2; omega)),
          by ext a; simp only [mem_biUnion, mem_univ, true_and, mem_filter]
             refine ⟨fun ⟨_, h, _⟩ => h, fun ha => ?_⟩
             have hp : 1 ≤ ht a := by simpa only [card_singleton] using le_sup (f := card) (h1 a ha)
             have hm : ht a ≤ k + 1 := Finset.sup_le fun S hS => by
               obtain ⟨hsu, hmo, _, _⟩ := mem_filter.1 hS
               by_contra! h; exact hl ⟨S, mem_powerset.1 hsu, hmo, by omega⟩
             exact ⟨⟨ht a - 1, by omega⟩, ha, by dsimp; omega⟩⟩
        obtain ⟨haU, hae⟩ := mem_filter.1 ha; obtain ⟨hbU, hbe⟩ := mem_filter.1 hb
        by_contra! h
        exact (hstep haU hbU (lt_of_le_of_ne hab fun e => lt_irrefl _ (e ▸ h)) h.le).ne (hae.trans hbe.symm)
  intro ε hε
  obtain ⟨N, hN⟩ := exists_nat_ge ((1 / ε) ^ 2)
  refine eventually_atTop.2 ⟨N, fun n hn x _ => ?_⟩
  let k := ⌈Real.sqrt (2 * (n : ℝ))⌉₊
  have hcard : 2 * n ≤ k * (k + 3) := by
    have hk : Real.sqrt (2 * (n : ℝ)) ≤ k := Nat.le_ceil _
    have hq := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * n by positivity)
    have := pow_le_pow_left₀ (Real.sqrt_nonneg _) hk 2
    exact_mod_cast (by nlinarith [Nat.cast_nonneg (α := ℝ) k] : (2 : ℝ) * n ≤ k * (k + 3))
  obtain ⟨W, hmo, hdj, hcv⟩ := hf x k univ (by simpa using hcard)
  refine ⟨k, W, hmo, hdj, hcv, ?_⟩
  have hsm : (1 : ℝ) ≤ Real.sqrt n * ε := (div_le_iff₀ hε).1 <|
    (Real.sqrt_sq (by positivity : (0 : ℝ) ≤ 1 / ε)).symm.trans_le <|
      Real.sqrt_le_sqrt (hN.trans (by exact_mod_cast hn))
  have hce : (k : ℝ) < Real.sqrt (2 * (n : ℝ)) + 1 := Nat.ceil_lt_add_one (Real.sqrt_nonneg _)
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)] at hce
  nlinarith only [hce, hsm]
