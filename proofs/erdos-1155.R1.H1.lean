import OMAReductions.R_erdos_1155_R1
import Mathlib

open OMA.S_erdos_1155 Finset Filter

variable {n : ℕ}

private theorem smaller {E : Finset (Sym2 (Fin n))} {t : Finset (Fin n)} (ht : t ∈ triangles E) :
    (E \ t.sym2).card < E.card ∧ triangles (E \ t.sym2) ⊆ (triangles E).erase t := by
  obtain ⟨hc,hs⟩ := Finset.mem_filter.mp ht
  have hc3 := (Finset.mem_powersetCard.mp hc).2
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  have he := hs x hx y hy ne
  have hm : s(x,y) ∈ t.sym2 := by simp [hx,hy]
  constructor
  · apply Finset.card_lt_card
    exact ⟨Finset.sdiff_subset,fun h => (Finset.mem_sdiff.mp (h he)).2 hm⟩
  · intro u hu
    obtain ⟨hu',hu''⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨hu',?_⟩⟩
    · rintro rfl
      exact (Finset.mem_sdiff.mp (hu'' x hx y hy ne)).2 hm
    · intro a ha b hb hn
      exact (Finset.mem_sdiff.mp (hu'' a ha b hb hn)).1

private theorem next_size {E : Finset (Sym2 (Fin n))} {t : Finset (Fin n)} {r : ℕ}
    (h : (triangles E).card ≤ r+1) (ht : t ∈ triangles E) :
    (triangles (E \ t.sym2)).card ≤ r := by
  have a := Finset.card_le_card (smaller ht).2
  rw [Finset.card_erase_of_mem ht] at a
  omega

theorem OMA.solution : OMA.R_erdos_1155_R1.H1 := by
  intro n F base step r hr
  have all (r : ℕ) (E : Finset (Sym2 (Fin n))) (h : (triangles E).card ≤ r)
      (m : ℕ) (hm : E.card ≤ m) : F r r E = expRemaining m E := by
    induction r generalizing E m with
    | zero =>
      have he := Finset.card_eq_zero.mp (Nat.eq_zero_of_le_zero h)
      cases m <;> simp [base,expRemaining,he]
    | succ r ih =>
      rw [step]
      have idle : ((r:ℚ)+1-(triangles E).card) * F r r E =
          ((r:ℚ)+1-(triangles E).card) * expRemaining m E := by
        by_cases hs : (triangles E).card ≤ r
        · rw [ih E hs m hm]
        · have e : (triangles E).card = r+1 := by omega
          simp [e]
      rw [idle]
      have hits : (∑ t ∈ triangles E, F r r (E \ t.sym2)) =
          ((triangles E).card:ℚ) * expRemaining m E := by
        by_cases he : triangles E = ∅
        · simp [he]
        obtain ⟨t,ht⟩ := Finset.nonempty_iff_ne_empty.mpr he
        have hn := (smaller ht).1
        cases m with
        | zero => omega
        | succ m =>
          have nz : ((triangles E).card:ℚ) ≠ 0 := by
            exact_mod_cast (Finset.card_pos.mpr ⟨t,ht⟩).ne'
          rw [expRemaining,if_neg he,mul_div_cancel₀ _ nz]
          apply Finset.sum_congr rfl
          intro u hu
          exact ih _ (next_size h hu) m (by have := (smaller hu).1; omega)
      rw [hits,div_eq_iff (by positivity)]
      ring
  apply all r _ hr
  apply le_trans (Finset.card_le_univ _)
  rw [Sym2.card,Fintype.card_fin,Nat.choose_two_right]
  have h : n ≤ n^2 := Nat.le_self_pow (by decide) n
  rw [Nat.add_sub_cancel]
  exact Nat.div_le_of_le_mul (by nlinarith)
