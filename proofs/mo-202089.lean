import OMAStatements.S_mo_202089
import Mathlib

open Finset

namespace P14J6M202089

open OMA.S_mo_202089

theorem card_eq_sum_deg {m n : ℕ} (E : Finset (Fin m × Fin n)) :
    E.card = ∑ c : Fin n, (E.filter (fun p => p.2 = c)).card :=
  card_eq_sum_card_fiberwise (f := Prod.snd) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))

theorem card_rows {m n : ℕ} (E : Finset (Fin m × Fin n)) (c : Fin n) :
    (univ.filter (fun r : Fin m => (r, c) ∈ E)).card = (E.filter (fun p => p.2 = c)).card := by
  apply Finset.card_bij (fun r _ => (r, c))
  · intro r hr
    simp only [mem_filter, mem_univ, true_and] at hr
    simp only [mem_filter]
    exact ⟨hr, by simp⟩
  · intro a _ b _ h
    simpa using h
  · intro p hp
    rw [mem_filter] at hp
    refine ⟨p.1, ?_, ?_⟩
    · simp only [mem_filter, mem_univ, true_and]
      rw [← hp.2]
      exact hp.1
    · rw [← hp.2]

theorem dc {m n : ℕ} (s t : ℕ) (E : Finset (Fin m × Fin n)) (h : ¬ HasSubboard E s t)
    (ht : 1 ≤ t) :
    ∑ c : Fin n, ((E.filter (fun p => p.2 = c)).card).choose s ≤ (t - 1) * m.choose s := by
  classical
  have h1 := sum_card_bipartiteAbove_eq_sum_card_bipartiteBelow
    (r := fun (A : Finset (Fin m)) (c : Fin n) => ∀ r ∈ A, (r, c) ∈ E)
    (s := powersetCard s (univ : Finset (Fin m))) (t := (univ : Finset (Fin n)))
  have hR : ∀ c : Fin n, ((powersetCard s (univ : Finset (Fin m))).bipartiteBelow
      (fun A c => ∀ r ∈ A, (r, c) ∈ E) c).card = ((E.filter (fun p => p.2 = c)).card).choose s := by
    intro c
    rw [← card_rows, ← card_powersetCard]
    congr 1
    ext A
    simp only [bipartiteBelow, mem_filter, mem_powersetCard, subset_iff, mem_univ, true_and,
      implies_true]
    tauto
  have hL : ∀ A ∈ powersetCard s (univ : Finset (Fin m)),
      ((univ : Finset (Fin n)).bipartiteAbove (fun A c => ∀ r ∈ A, (r, c) ∈ E) A).card ≤ t - 1 := by
    intro A hA
    by_contra hlt
    push Not at hlt
    obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq
      (show t ≤ ((univ : Finset (Fin n)).bipartiteAbove (fun A c => ∀ r ∈ A, (r, c) ∈ E) A).card by
        omega)
    apply h
    refine ⟨A, B, (mem_powersetCard.1 hA).2, hBc, ?_⟩
    intro p hp
    rw [mem_product] at hp
    have := hB hp.2
    simp only [bipartiteAbove, mem_filter, mem_univ, true_and] at this
    exact this p.1 hp.1
  calc ∑ c : Fin n, ((E.filter (fun p => p.2 = c)).card).choose s
      = ∑ c : Fin n, ((powersetCard s (univ : Finset (Fin m))).bipartiteBelow
          (fun A c => ∀ r ∈ A, (r, c) ∈ E) c).card := Finset.sum_congr rfl (fun c _ => (hR c).symm)
    _ = ∑ A ∈ powersetCard s (univ : Finset (Fin m)),
          ((univ : Finset (Fin n)).bipartiteAbove (fun A c => ∀ r ∈ A, (r, c) ∈ E) A).card := h1.symm
    _ ≤ ∑ A ∈ powersetCard s (univ : Finset (Fin m)), (t - 1) := sum_le_sum hL
    _ = (t - 1) * m.choose s := by simp [card_powersetCard, mul_comm]

theorem kst_real {m n : ℕ} (s t : ℕ) (hs : 1 ≤ s) (ht : 1 ≤ t) (E : Finset (Fin m × Fin n))
    (hdc : ∑ c : Fin n, ((E.filter (fun p => p.2 = c)).card).choose s ≤ (t - 1) * m.choose s) :
    (E.card : ℝ) ≤ ((t : ℝ) - 1) ^ (1 / (s : ℝ)) * (m : ℝ) * (n : ℝ) ^ (1 - 1 / (s : ℝ)) +
      ((s : ℝ) - 1) * (n : ℝ) := by
  set d : Fin n → ℕ := fun c => (E.filter (fun p => p.2 = c)).card with hd
  set z : Fin n → ℕ := fun c => d c + 1 - s with hz
  have hz1 : ∑ c, z c ^ s ≤ (t - 1) * m ^ s := by
    calc ∑ c, z c ^ s ≤ ∑ c, s.factorial * (d c).choose s := sum_le_sum (fun c _ => by
            rw [← Nat.descFactorial_eq_factorial_mul_choose]
            exact Nat.pow_sub_le_descFactorial _ _)
      _ = s.factorial * ∑ c, (d c).choose s := by rw [mul_sum]
      _ ≤ s.factorial * ((t - 1) * m.choose s) := Nat.mul_le_mul_left _ hdc
      _ = (t - 1) * m.descFactorial s := by rw [Nat.descFactorial_eq_factorial_mul_choose]; ring
      _ ≤ (t - 1) * m ^ s := Nat.mul_le_mul_left _ (Nat.descFactorial_le_pow _ _)
  have hE : E.card ≤ ∑ c, z c + n * (s - 1) := by
    rw [card_eq_sum_deg]
    calc ∑ c, d c ≤ ∑ c, (z c + (s - 1)) := sum_le_sum (fun c _ => by simp only [hz]; omega)
      _ = ∑ c, z c + n * (s - 1) := by rw [sum_add_distrib]; simp
  have hER : (E.card : ℝ) ≤ (∑ c, (z c : ℝ)) + (n : ℝ) * ((s : ℝ) - 1) := by
    have : ((E.card : ℕ) : ℝ) ≤ ((∑ c, z c + n * (s - 1) : ℕ) : ℝ) := by exact_mod_cast hE
    push_cast [Nat.cast_sub hs] at this
    exact this
  have hZ0 : 0 ≤ ∑ c, (z c : ℝ) := by positivity
  obtain ⟨k, rfl⟩ : ∃ k, s = k + 1 := ⟨s - 1, by omega⟩
  have hz1' : (∑ c, (z c : ℝ) ^ (k + 1)) ≤ ((t : ℝ) - 1) * (m : ℝ) ^ (k + 1) := by
    have : ((∑ c, z c ^ (k + 1) : ℕ) : ℝ) ≤ (((t - 1) * m ^ (k + 1) : ℕ) : ℝ) := by
      exact_mod_cast hz1
    push_cast [Nat.cast_sub ht] at this
    exact this
  have htm : 0 ≤ ((t : ℝ) - 1) * (m : ℝ) ^ (k + 1) := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    have : (0 : ℝ) ≤ (t : ℝ) - 1 := by linarith
    positivity
  have hpow : (∑ c, (z c : ℝ)) ^ (k + 1) ≤ (n : ℝ) ^ k * (((t : ℝ) - 1) * (m : ℝ) ^ (k + 1)) := by
    rcases Nat.eq_zero_or_pos n with hn | hn
    · subst hn
      simp only [univ_eq_empty, sum_empty]
      rw [zero_pow (by omega)]
      positivity
    · have hj := pow_sum_div_card_le_sum_pow (s := (univ : Finset (Fin n)))
        (f := fun c => (z c : ℝ)) (fun _ _ => by positivity) k
      simp only [card_univ, Fintype.card_fin] at hj
      have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
      rw [div_le_iff₀ (by positivity)] at hj
      calc _ ≤ (∑ c, (z c : ℝ) ^ (k + 1)) * (n : ℝ) ^ k := hj
        _ ≤ (((t : ℝ) - 1) * (m : ℝ) ^ (k + 1)) * (n : ℝ) ^ k := by gcongr
        _ = _ := by ring
  set B : ℝ := ((t : ℝ) - 1) ^ (1 / ((k + 1 : ℕ) : ℝ)) * (m : ℝ) *
    (n : ℝ) ^ (1 - 1 / ((k + 1 : ℕ) : ℝ)) with hB
  have ht0 : (0 : ℝ) ≤ (t : ℝ) - 1 := by
    have : (1 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hB0 : 0 ≤ B := by positivity
  have hBpow : B ^ (k + 1) = (n : ℝ) ^ k * (((t : ℝ) - 1) * (m : ℝ) ^ (k + 1)) := by
    rw [hB, mul_pow, mul_pow, one_div, Real.rpow_inv_natCast_pow ht0 (by omega),
      ← Real.rpow_natCast ((n : ℝ) ^ _), ← Real.rpow_mul (by positivity)]
    have : (1 - ((k + 1 : ℕ) : ℝ)⁻¹) * ((k + 1 : ℕ) : ℝ) = (k : ℝ) := by
      push_cast
      field_simp
      ring
    rw [this, Real.rpow_natCast]
    ring
  have hZB : (∑ c, (z c : ℝ)) ≤ B := by
    rw [← pow_le_pow_iff_left₀ hZ0 hB0 (show k + 1 ≠ 0 by omega), hBpow]
    exact hpow
  push_cast at hER ⊢
  linarith

theorem reiman {m n : ℕ} (hn : 0 < n) (E : Finset (Fin m × Fin n)) (h : ¬ HasSubboard E 2 2) :
    (E.card : ℝ) ≤ ((n : ℝ) / 2) * (1 + Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ))) := by
  have hdc := dc 2 2 E h (by norm_num)
  have hdcR : ∑ c : Fin n, (((E.filter (fun p => p.2 = c)).card : ℝ) *
      (((E.filter (fun p => p.2 = c)).card : ℝ) - 1) / 2) ≤ (m : ℝ) * ((m : ℝ) - 1) / 2 := by
    have : ((∑ c : Fin n, ((E.filter (fun p => p.2 = c)).card).choose 2 : ℕ) : ℝ) ≤
        (((2 - 1) * m.choose 2 : ℕ) : ℝ) := by exact_mod_cast hdc
    push_cast [Nat.cast_choose_two] at this
    simpa using this
  have hEsum : (E.card : ℝ) = ∑ c : Fin n, ((E.filter (fun p => p.2 = c)).card : ℝ) := by
    rw [card_eq_sum_deg]
    push_cast
    rfl
  have hcs := sq_sum_le_card_mul_sum_sq (s := (univ : Finset (Fin n)))
    (f := fun c => ((E.filter (fun p => p.2 = c)).card : ℝ))
  simp only [card_univ, Fintype.card_fin] at hcs
  have hsq : ∑ c : Fin n, ((E.filter (fun p => p.2 = c)).card : ℝ) ^ 2 ≤
      (m : ℝ) * ((m : ℝ) - 1) + E.card := by
    have : ∑ c : Fin n, ((E.filter (fun p => p.2 = c)).card : ℝ) ^ 2 =
        2 * ∑ c : Fin n, (((E.filter (fun p => p.2 = c)).card : ℝ) *
          (((E.filter (fun p => p.2 = c)).card : ℝ) - 1) / 2) +
          ∑ c : Fin n, ((E.filter (fun p => p.2 = c)).card : ℝ) := by
      rw [mul_sum, ← sum_add_distrib]
      apply sum_congr rfl
      intro c _
      ring
    rw [this, hEsum]
    linarith
  rw [← hEsum] at hcs
  have hquad : (E.card : ℝ) ^ 2 ≤ (n : ℝ) * ((m : ℝ) * ((m : ℝ) - 1) + E.card) := by
    calc (E.card : ℝ) ^ 2 ≤ (n : ℝ) * ∑ c : Fin n, ((E.filter (fun p => p.2 = c)).card : ℝ) ^ 2 :=
          hcs
      _ ≤ _ := by gcongr
  have hnpos : (0 : ℝ) < n := by exact_mod_cast hn
  have hmm : 0 ≤ (m : ℝ) * ((m : ℝ) - 1) := by
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm; simp
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
  have harg : 0 ≤ 1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ) := by
    have : 0 ≤ 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ) := by
      apply div_nonneg _ hnpos.le
      nlinarith
    linarith
  set S := Real.sqrt (1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ)) with hS
  have hS0 : 0 ≤ S := Real.sqrt_nonneg _
  have hS2 : S ^ 2 = 1 + 4 * (m : ℝ) * ((m : ℝ) - 1) / (n : ℝ) := Real.sq_sqrt harg
  have hS2' : (n : ℝ) * S ^ 2 = n + 4 * (m : ℝ) * ((m : ℝ) - 1) := by
    rw [hS2]
    field_simp
  by_contra hcon
  push Not at hcon
  have h1 : (n : ℝ) * S < 2 * E.card - n := by linarith
  have h2 : ((n : ℝ) * S) ^ 2 < (2 * E.card - n) ^ 2 := by
    have : 0 ≤ (n : ℝ) * S := by positivity
    nlinarith
  have h3 : ((n : ℝ) * S) ^ 2 = (n : ℝ) * (n + 4 * (m : ℝ) * ((m : ℝ) - 1)) := by
    rw [← hS2']
    ring
  nlinarith

theorem part1a {m n t : ℕ} (ht : 1 ≤ t) (E : Finset (Fin m × Fin n)) (hE : m * (t - 1) < E.card) :
    HasSubboard E 1 t := by
  have hrow : E.card = ∑ r : Fin m, (E.filter (fun p => p.1 = r)).card :=
    card_eq_sum_card_fiberwise (f := Prod.fst) (t := univ) (fun _ _ => mem_coe.2 (mem_univ _))
  obtain ⟨r, hr⟩ : ∃ r : Fin m, t ≤ (E.filter (fun p => p.1 = r)).card := by
    by_contra hcon
    push Not at hcon
    have : E.card ≤ m * (t - 1) := by
      rw [hrow]
      calc ∑ r : Fin m, (E.filter (fun p => p.1 = r)).card ≤ ∑ r : Fin m, (t - 1) :=
            sum_le_sum (fun r _ => by have := hcon r; omega)
        _ = m * (t - 1) := by simp
    omega
  have hS : ((E.filter (fun p => p.1 = r)).image Prod.snd).card =
      (E.filter (fun p => p.1 = r)).card := by
    apply card_image_of_injOn
    intro p hp q hq hpq
    simp only [coe_filter, Set.mem_ofPred_eq] at hp hq
    exact Prod.ext (hp.2.trans hq.2.symm) hpq
  obtain ⟨B, hB, hBc⟩ := exists_subset_card_eq (show t ≤ ((E.filter (fun p => p.1 = r)).image Prod.snd).card by omega)
  refine ⟨{r}, B, card_singleton _, hBc, ?_⟩
  intro p hp
  rw [mem_product, mem_singleton] at hp
  have := hB hp.2
  simp only [mem_image, mem_filter] at this
  obtain ⟨q, ⟨hqE, hq1⟩, hq2⟩ := this
  have : q = p := Prod.ext (hq1.trans hp.1.symm) hq2
  rw [← this]
  exact hqE

theorem part1b {m n t : ℕ} (ht : 1 ≤ t) (htn : t ≤ n) :
    ∃ E : Finset (Fin m × Fin n), E.card = m * (t - 1) ∧ ¬ HasSubboard E 1 t := by
  let C : Finset (Fin n) := (univ : Finset (Fin (t - 1))).map (Fin.castLEEmb (by omega))
  have hC : C.card = t - 1 := by simp [C]
  refine ⟨univ ×ˢ C, by simp [card_product, hC], ?_⟩
  rintro ⟨A, B, hA, hB, hsub⟩
  obtain ⟨r, rfl⟩ := card_eq_one.1 hA
  have hBC : B ⊆ C := by
    intro c hc
    have := hsub (mem_product.2 ⟨mem_singleton_self r, hc⟩ : (r, c) ∈ ({r} : Finset (Fin m)) ×ˢ B)
    exact (mem_product.1 this).2
  have := card_le_card hBC
  omega

theorem fano_key : ∀ a1 a2 b1 b2 : Fin 7, a1 ≠ a2 → b1 ≠ b2 →
    (b1 - a1 = 0 ∨ b1 - a1 = 1 ∨ b1 - a1 = 3) → (b2 - a1 = 0 ∨ b2 - a1 = 1 ∨ b2 - a1 = 3) →
    (b1 - a2 = 0 ∨ b1 - a2 = 1 ∨ b1 - a2 = 3) → (b2 - a2 = 0 ∨ b2 - a2 = 1 ∨ b2 - a2 = 3) →
    False := by
  decide

theorem fanoB : ∃ E : Finset (Fin 7 × Fin 7), E.card = 21 ∧ ¬ HasSubboard E 2 2 := by
  refine ⟨univ.filter (fun p : Fin 7 × Fin 7 => p.2 - p.1 = 0 ∨ p.2 - p.1 = 1 ∨ p.2 - p.1 = 3),
    by decide, ?_⟩
  rintro ⟨A, B, hA, hB, hsub⟩
  obtain ⟨a1, a2, ha, rfl⟩ := card_eq_two.1 hA
  obtain ⟨b1, b2, hb, rfl⟩ := card_eq_two.1 hB
  have m11 := hsub (mem_product.2 ⟨by simp, by simp⟩ : (a1, b1) ∈ ({a1, a2} : Finset (Fin 7)) ×ˢ ({b1, b2} : Finset (Fin 7)))
  have m12 := hsub (mem_product.2 ⟨by simp, by simp⟩ : (a1, b2) ∈ ({a1, a2} : Finset (Fin 7)) ×ˢ ({b1, b2} : Finset (Fin 7)))
  have m21 := hsub (mem_product.2 ⟨by simp, by simp⟩ : (a2, b1) ∈ ({a1, a2} : Finset (Fin 7)) ×ˢ ({b1, b2} : Finset (Fin 7)))
  have m22 := hsub (mem_product.2 ⟨by simp, by simp⟩ : (a2, b2) ∈ ({a1, a2} : Finset (Fin 7)) ×ˢ ({b1, b2} : Finset (Fin 7)))
  simp only [mem_filter, mem_univ, true_and] at m11 m12 m21 m22
  exact fano_key a1 a2 b1 b2 ha hb m11 m12 m21 m22

theorem fanoA : ∀ E : Finset (Fin 7 × Fin 7), 22 ≤ E.card → HasSubboard E 2 2 := by
  intro E hE
  by_contra h
  have := reiman (m := 7) (n := 7) (by norm_num) E h
  have h25 : Real.sqrt (1 + 4 * ((7 : ℕ) : ℝ) * (((7 : ℕ) : ℝ) - 1) / ((7 : ℕ) : ℝ)) = 5 := by
    rw [show (1 + 4 * ((7 : ℕ) : ℝ) * (((7 : ℕ) : ℝ) - 1) / ((7 : ℕ) : ℝ)) = 5 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [h25] at this
  have hE' : (22 : ℝ) ≤ E.card := by exact_mod_cast hE
  norm_num at this
  linarith

theorem swap_no {m n : ℕ} (s t : ℕ) (E : Finset (Fin m × Fin n)) (h : ¬ HasSubboard E s t) :
    ¬ HasSubboard (E.map (Equiv.prodComm (Fin m) (Fin n)).toEmbedding) t s := by
  rintro ⟨A, B, hA, hB, hsub⟩
  apply h
  refine ⟨B, A, hB, hA, ?_⟩
  intro p hp
  rw [mem_product] at hp
  have := hsub (mem_product.2 ⟨hp.2, hp.1⟩ : (p.2, p.1) ∈ A ×ˢ B)
  rw [mem_map] at this
  obtain ⟨q, hq, hqe⟩ := this
  have : q = p := by
    simp only [Equiv.toEmbedding_apply, Equiv.prodComm_apply, Prod.swap, Prod.mk.injEq] at hqe
    exact Prod.ext hqe.2 hqe.1
  rw [← this]
  exact hq

end P14J6M202089

open P14J6M202089 in
theorem OMA.solution : type_of% @OMA.S_mo_202089.main := by
  refine ⟨?_, ?_, ?_, ⟨fanoA, fanoB⟩⟩
  · intro m n t ht htn
    exact ⟨fun E hE => part1a ht E hE, part1b ht htn⟩
  · intro m n s t hs ht E h
    refine ⟨dc s t E h ht, kst_real s t hs ht E (dc s t E h ht), ?_⟩
    have := kst_real t s ht hs (E.map (Equiv.prodComm (Fin m) (Fin n)).toEmbedding)
      (dc t s _ (swap_no s t E h) hs)
    rwa [card_map] at this
  · intro m n hn E h
    exact reiman hn E h
