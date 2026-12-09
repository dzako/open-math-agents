import OMAReductions.R_opg_caccetta_haggkvist_conjecture_R3

open OMA.S_opg_caccetta_haggkvist_conjecture

private lemma finRotate_val {k : ℕ} (hk : 2 ≤ k) (i : Fin k) :
    (finRotate k i).val = if i.val + 1 < k then i.val + 1 else 0 := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  rcases i with ⟨iv, hi⟩
  split_ifs with hlt
  · dsimp only at hlt
    have h : iv < m := by omega
    rw [finRotate_of_lt h]
  · dsimp only at hlt
    have h : iv = m := by omega
    subst h
    rw [finRotate_last']

theorem OMA.solution : OMA.R_opg_caccetta_haggkvist_conjecture_R3.H1 := by
  intro V _ _ G _ r hr hloop hdeg hsemi
  classical
  have hcard_gt_r : r < Fintype.card V := by
    obtain ⟨v₀⟩ := ‹Nonempty V›
    have hle : r ≤ outdegree G v₀ := hdeg v₀
    have hsub : (Finset.univ.filter (fun w => G.Adj v₀ w)) ⊆ Finset.univ.erase v₀ := by
      intro w hw
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hw
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ w⟩
      rintro rfl
      exact hloop w hw
    have hcard_le := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem (Finset.mem_univ v₀), Finset.card_univ] at hcard_le
    unfold outdegree at hle
    have hpos : 0 < Fintype.card V := Fintype.card_pos
    omega
  by_cases h2 : ∃ u v : V, u ≠ v ∧ G.Adj u v ∧ G.Adj v u
  · obtain ⟨u, v, huv, h1, h2'⟩ := h2
    refine ⟨2, ?_, le_rfl, fun i => if i = 0 then u else v, ?_, ?_⟩
    · have hlt : (1 : ℚ) < (Fintype.card V : ℚ) / (r : ℚ) := by
        rw [one_lt_div (by positivity : (0 : ℚ) < (r : ℚ))]
        exact_mod_cast hcard_gt_r
      have hceil : 1 < ⌈(Fintype.card V : ℚ) / (r : ℚ)⌉₊ := by
        rw [Nat.lt_ceil]; simpa using hlt
      omega
    · intro i j hij
      fin_cases i <;> fin_cases j <;> simp_all
    · intro i
      have hr0 : finRotate 2 (0 : Fin 2) = (1 : Fin 2) := by decide
      have hr1 : finRotate 2 (1 : Fin 2) = (0 : Fin 2) := by decide
      fin_cases i
      · change G.Adj (if (0 : Fin 2) = 0 then u else v) (if finRotate 2 0 = 0 then u else v)
        simp [hr0, h1]
      · change G.Adj (if (1 : Fin 2) = 0 then u else v) (if finRotate 2 1 = 0 then u else v)
        simp [hr1, h2']
  · push Not at h2
    -- Tournament: no 2-cycles, so ∑ outdeg ≤ n*(n-1)/2, hence 2*r < n and ⌈n/r⌉ ≥ 3
    have h2r_lt : 2 * r < Fintype.card V := by
      let E : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.1 p.2)
      have hE_ge : Fintype.card V * r ≤ E.card := by
        have hEsum : E.card = ∑ v : V, (Finset.univ.filter (fun w : V => G.Adj v w)).card := by
          simp only [E, Finset.card_filter]
          rw [Fintype.sum_prod_type]
        calc Fintype.card V * r
            = ∑ _v : V, r := by simp
          _ ≤ ∑ v : V, outdegree G v := Finset.sum_le_sum fun v _ => hdeg v
          _ = E.card := hEsum.symm
      have h2E_le : 2 * E.card ≤ Fintype.card V * (Fintype.card V - 1) := by
        let E' : Finset (V × V) := Finset.univ.filter (fun p => G.Adj p.2 p.1)
        have hcard_eq : E'.card = E.card := by
          refine Finset.card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
          · intro p hp; simp only [E, E', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
          · intro p₁ _ p₂ _ heq; exact Prod.ext (congrArg Prod.snd heq) (congrArg Prod.fst heq)
          · intro p hp; refine ⟨(p.2, p.1), ?_, rfl⟩
            simp only [E, E', Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢; exact hp
        have hdisj : Disjoint E E' := by
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [E, E', Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
          by_cases heq : p.1 = p.2
          · rw [heq] at hp1; exact hloop p.2 hp1
          · exact h2 p.1 p.2 heq hp1 hp2
        have hsub : E ∪ E' ⊆ Finset.univ.offDiag := by
          intro p hp
          simp only [Finset.mem_union, E, E', Finset.mem_filter, Finset.mem_univ, true_and,
            Finset.mem_offDiag] at hp ⊢
          intro heq
          rcases hp with h | h
          · rw [heq] at h; exact hloop p.2 h
          · rw [heq] at h; exact hloop p.2 h
        have hle := Finset.card_le_card hsub
        rw [Finset.card_union_of_disjoint hdisj, hcard_eq, Finset.offDiag_card, Finset.card_univ] at hle
        have hmul : Fintype.card V * Fintype.card V - Fintype.card V =
            Fintype.card V * (Fintype.card V - 1) := by
          rw [Nat.mul_sub_left_distrib, mul_one]
        omega
      have hpos : 0 < Fintype.card V := Fintype.card_pos
      have hmul2 : Fintype.card V * (2 * r) ≤ Fintype.card V * (Fintype.card V - 1) := by
        calc Fintype.card V * (2 * r) = 2 * (Fintype.card V * r) := by ring
          _ ≤ 2 * E.card := Nat.mul_le_mul_left 2 hE_ge
          _ ≤ Fintype.card V * (Fintype.card V - 1) := h2E_le
      have hle_sub : 2 * r ≤ Fintype.card V - 1 := Nat.le_of_mul_le_mul_left hmul2 hpos
      omega
    have hceil3 : 3 ≤ ⌈(Fintype.card V : ℚ) / (r : ℚ)⌉₊ := by
      have hlt : (2 : ℚ) < (Fintype.card V : ℚ) / (r : ℚ) := by
        rw [lt_div_iff₀ (by positivity : (0 : ℚ) < (r : ℚ))]
        exact_mod_cast h2r_lt
      have hceil : 2 < ⌈(Fintype.card V : ℚ) / (r : ℚ)⌉₊ := by
        rw [Nat.lt_ceil]; simpa using hlt
      omega
    -- Existence of SOME directed cycle
    have hex_cyc : ∃ k, HasDirectedCycleOfLength G k := by
      have hout : ∀ v : V, ∃ w : V, G.Adj v w := by
        intro v
        have hpos : 0 < (Finset.univ.filter (fun w => G.Adj v w)).card := by
          have := hdeg v; unfold outdegree at this; omega
        obtain ⟨w, hw⟩ := Finset.card_pos.mp hpos
        exact ⟨w, (Finset.mem_filter.mp hw).2⟩
      choose f hf using hout
      obtain ⟨v₀⟩ := ‹Nonempty V›
      let g : Fin (Fintype.card V + 1) → V := fun i => f^[i.val] v₀
      have hlt : Fintype.card V < Fintype.card (Fin (Fintype.card V + 1)) := by simp
      obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt g hlt
      have hex_pair : ∃ a b : ℕ, a < b ∧ f^[a] v₀ = f^[b] v₀ := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with h | h
        · exact ⟨i.val, j.val, h, heq⟩
        · exact ⟨j.val, i.val, h, heq.symm⟩
      -- Choose pair with minimal b - a
      have hex_d : ∃ d : ℕ, 0 < d ∧ ∃ a : ℕ, f^[a] v₀ = f^[a + d] v₀ := by
        obtain ⟨a, b, hab, heq'⟩ := hex_pair
        exact ⟨b - a, by omega, a, by rw [show a + (b - a) = b by omega]; exact heq'⟩
      let d := Nat.find hex_d
      have hd_spec := Nat.find_spec hex_d
      have hd_pos : 0 < d := hd_spec.1
      obtain ⟨a, ha⟩ := hd_spec.2
      change f^[a] v₀ = f^[a + d] v₀ at ha
      have hd_ge2 : 2 ≤ d := by
        by_contra hlt2
        have hd1 : d = 1 := by omega
        have ha1 : f^[a] v₀ = f (f^[a] v₀) := by
          calc f^[a] v₀ = f^[a + d] v₀ := ha
            _ = f^[a + 1] v₀ := by rw [hd1]
            _ = f (f^[a] v₀) := Function.iterate_succ_apply' f a v₀
        have hself : G.Adj (f^[a] v₀) (f^[a] v₀) := by
          have h := hf (f^[a] v₀)
          conv_rhs at h => rw [← ha1]
          exact h
        exact hloop (f^[a] v₀) hself
      refine ⟨d, hd_ge2, fun idx => f^[a + idx.val] v₀, ?_, ?_⟩
      · intro idx₁ idx₂ heq'
        by_contra hne
        have hmin : ∀ x y : Fin d, x.val < y.val → f^[a + x.val] v₀ = f^[a + y.val] v₀ → False := by
          intro x y hxy hxyeq
          have hd' : y.val - x.val < d := by omega
          have hcontra := Nat.find_min hex_d hd'
          apply hcontra
          refine ⟨by omega, a + x.val, ?_⟩
          rw [show a + x.val + (y.val - x.val) = a + y.val by omega]
          exact hxyeq
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with h | h
        · exact hmin idx₁ idx₂ h heq'
        · exact hmin idx₂ idx₁ h heq'.symm
      · intro idx
        dsimp only
        have hrot := finRotate_val hd_ge2 idx
        by_cases hlt' : idx.val + 1 < d
        · rw [if_pos hlt'] at hrot
          rw [hrot, ← Nat.add_assoc, Function.iterate_succ_apply']
          exact hf (f^[a + idx.val] v₀)
        · rw [if_neg hlt'] at hrot
          have heq_idx : f^[a + d] v₀ = f^[a + idx.val + 1] v₀ := by
            congr 1; omega
          rw [hrot, add_zero, ha, heq_idx, Function.iterate_succ_apply']
          exact hf (f^[a + idx.val] v₀)
    -- Take the SHORTEST directed cycle; its length k must be 3!
    let k := Nat.find hex_cyc
    have hk_spec : HasDirectedCycleOfLength G k := Nat.find_spec hex_cyc
    have hk_ge3 : 3 ≤ k := by
      rcases hk_spec with ⟨hk2, c, hc_inj, hc_adj⟩
      by_contra hlt3
      have hk_eq : k = 2 := by omega
      have h01 : G.Adj (c ⟨0, by omega⟩) (c ⟨1, by omega⟩) := by
        have h := hc_adj ⟨0, by omega⟩
        have hr := finRotate_val hk2 ⟨0, by omega⟩
        dsimp only at hr
        rw [if_pos (by omega)] at hr
        have hfin : finRotate k ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hr
        rwa [hfin] at h
      have h10 : G.Adj (c ⟨1, by omega⟩) (c ⟨0, by omega⟩) := by
        have h := hc_adj ⟨1, by omega⟩
        have hr := finRotate_val hk2 ⟨1, by omega⟩
        dsimp only at hr
        rw [if_neg (by omega)] at hr
        have hfin : finRotate k ⟨1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hr
        rwa [hfin] at h
      have hne01 : c ⟨0, by omega⟩ ≠ c ⟨1, by omega⟩ := fun h => by
        have hv := congrArg Fin.val (hc_inj h); dsimp only at hv; omega
      exact h2 _ _ hne01 h01 h10
    have hk_le3 : k ≤ 3 := by
      by_contra hgt3
      rcases hk_spec with ⟨hk2, c, hc_inj, hc_adj⟩
      have hne02 : c ⟨0, by omega⟩ ≠ c ⟨2, by omega⟩ := fun h => by
        have hv := congrArg Fin.val (hc_inj h); dsimp only at hv; omega
      rcases hsemi (c ⟨0, by omega⟩) (c ⟨2, by omega⟩) hne02 with h02 | h20
      · -- Shortcut c 0 → c 2 → c 3 → ... → c (k-1) → c 0 gives a (k-1)-cycle!
        have hkm1 : HasDirectedCycleOfLength G (k - 1) := by
          refine ⟨by omega, fun i => if i.val = 0 then c ⟨0, by omega⟩ else c ⟨i.val + 1, by omega⟩, ?_, ?_⟩
          · intro i j heq
            dsimp only at heq
            by_cases hi : i.val = 0 <;> by_cases hj : j.val = 0
            · exact Fin.ext (by omega)
            · rw [if_pos hi, if_neg hj] at heq
              have hv := congrArg Fin.val (hc_inj heq); dsimp only at hv; omega
            · rw [if_neg hi, if_pos hj] at heq
              have hv := congrArg Fin.val (hc_inj heq); dsimp only at hv; omega
            · rw [if_neg hi, if_neg hj] at heq
              have hv := congrArg Fin.val (hc_inj heq); dsimp only at hv; exact Fin.ext (by omega)
          · intro i
            have hrot := finRotate_val (by omega : 2 ≤ k - 1) i
            by_cases hi0 : i.val = 0
            · have hnext : (finRotate (k - 1) i).val = 1 := by
                rw [hrot, if_pos (by omega)]; omega
              simp only [hi0, ↓reduceIte, hnext, show (1 : ℕ) ≠ 0 by omega]
              exact h02
            · by_cases hlast : i.val + 1 < k - 1
              · have hnext : (finRotate (k - 1) i).val = i.val + 1 := by
                  rw [hrot, if_pos hlast]
                simp only [hi0, ↓reduceIte, hnext, show i.val + 1 ≠ 0 by omega]
                have hadj := hc_adj ⟨i.val + 1, by omega⟩
                have hr := finRotate_val hk2 ⟨i.val + 1, by omega⟩
                dsimp only at hr
                rw [if_pos (by omega)] at hr
                have hfin : finRotate k ⟨i.val + 1, by omega⟩ = ⟨i.val + 1 + 1, by omega⟩ := Fin.ext hr
                rwa [hfin] at hadj
              · have hnext : (finRotate (k - 1) i).val = 0 := by
                  rw [hrot, if_neg hlast]
                simp only [hi0, ↓reduceIte, hnext]
                have hadj := hc_adj ⟨i.val + 1, by omega⟩
                have hr := finRotate_val hk2 ⟨i.val + 1, by omega⟩
                dsimp only at hr
                rw [if_neg (by omega)] at hr
                have hfin : finRotate k ⟨i.val + 1, by omega⟩ = ⟨0, by omega⟩ := Fin.ext hr
                rwa [hfin] at hadj
        exact Nat.find_min hex_cyc (by omega : k - 1 < k) hkm1
      · -- 3-cycle c 0 → c 1 → c 2 → c 0 contradicts minimality of k > 3!
        have h3cyc : HasDirectedCycleOfLength G 3 := by
          refine ⟨by omega, fun i => c ⟨i.val, by omega⟩, ?_, ?_⟩
          · intro i j heq
            have hv := congrArg (Fin.val (n := k)) (hc_inj heq)
            dsimp only at hv
            exact Fin.ext hv
          · intro i
            fin_cases i
            · dsimp only
              have hr3 : ((finRotate 3) ⟨0, by decide⟩).val = 1 := by decide
              simp only [hr3]
              have hadj := hc_adj ⟨0, by omega⟩
              have hr := finRotate_val hk2 ⟨0, by omega⟩
              dsimp only at hr
              rw [if_pos (by omega)] at hr
              have hfin : finRotate k ⟨0, by omega⟩ = ⟨1, by omega⟩ := Fin.ext hr
              rw [hfin] at hadj
              exact hadj
            · dsimp only
              have hr3 : ((finRotate 3) ⟨1, by decide⟩).val = 2 := by decide
              simp only [hr3]
              have hadj := hc_adj ⟨1, by omega⟩
              have hr := finRotate_val hk2 ⟨1, by omega⟩
              dsimp only at hr
              rw [if_pos (by omega)] at hr
              have hfin : finRotate k ⟨1, by omega⟩ = ⟨2, by omega⟩ := Fin.ext hr
              rw [hfin] at hadj
              exact hadj
            · dsimp only
              have hr3 : ((finRotate 3) ⟨2, by decide⟩).val = 0 := by decide
              simp only [hr3]
              exact h20
        exact Nat.find_min hex_cyc (by omega : 3 < k) h3cyc
    exact ⟨k, by omega, hk_spec⟩
