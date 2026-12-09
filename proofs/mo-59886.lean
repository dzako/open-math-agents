import OMAStatements.S_mo_59886

open Finset OMA.S_mo_59886

namespace OMA.X_mo_59886

private def code (a : Fin 8) (i : Fin 7) : Bool :=
  Bool.xor (Bool.xor (a.val.testBit 0 && (i.val+1).testBit 0)
    (a.val.testBit 1 && (i.val+1).testBit 1))
    (a.val.testBit 2 && (i.val+1).testBit 2)

private theorem marginal (i : Fin 7) (b : Bool) :
    ((univ : Finset (Fin 8)).filter (fun a => code a i = b)).card = 4 := by decide +revert

private theorem pair_marginal (i j : Fin 7) (b c : Bool) (h : i ≠ j) :
    ((univ : Finset (Fin 8)).filter (fun a => code a i = b ∧ code a j = c)).card = 2 := by
  decide +revert

private theorem code_card (a : Fin 8) :
    (∑ i : Fin 7, if code a i then (1 : ℕ) else 0) = if a = 0 then 0 else 4 := by decide +revert

private theorem code_norm (a : Fin 8) : ‖pt (code a)‖ = if a = 0 then 0 else 2 := by
  have hn : ‖pt (code a)‖^2 = ∑ i : Fin 7, if code a i then (1 : ℝ) else 0 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    apply sum_congr rfl
    intro i _
    cases h : code a i <;> simp [pt,h]
  have hc : (∑ i : Fin 7, if code a i then (1 : ℝ) else 0) = if a = 0 then 0 else 4 := by
    exact_mod_cast code_card a
  rw [hc] at hn
  split_ifs at hn ⊢ <;> nlinarith [norm_nonneg (pt (code a))]

end OMA.X_mo_59886

open OMA.X_mo_59886

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_59886.main) := by
  classical
  intro h
  let w (x : Fin 7 → Bool) : ℝ := ∑ a : Fin 8, if code a = x then 1/8 else 0
  have hmass (P : (Fin 7 → Bool) → Prop) [DecidablePred P] :
      (∑ x, if P x then w x else 0) =
        ((univ : Finset (Fin 8)).filter (fun a => P (code a))).card / (8 : ℝ) := by
    calc
      _ = ∑ x, ∑ a : Fin 8, if code a = x then (if P x then (1:ℝ)/8 else 0) else 0 := by
        apply sum_congr rfl
        intro x _
        by_cases hp : P x
        · simp [w,hp]
        · simp [w,hp]
      _ = ∑ a : Fin 8, ∑ x, if code a = x then (if P x then (1:ℝ)/8 else 0) else 0 := sum_comm
      _ = ∑ a : Fin 8, if P (code a) then (1:ℝ)/8 else 0 := by simp
      _ = _ := by rw [← sum_filter]; simp [div_eq_mul_inv, nsmul_eq_mul]
  have hnon (x : Fin 7 → Bool) : 0 ≤ w x := sum_nonneg fun a _ => by split <;> norm_num
  have htot : ∑ x, w x = 1 := by
    simpa using hmass (fun _ => True)
  have hmarg (i : Fin 7) (b : Bool) : (∑ x, if x i = b then w x else 0) = 1/2 := by
    rw [hmass (fun x => x i = b), marginal]
    norm_num
  have htwo (s : Finset (Fin 7)) (b : Fin 7 → Bool) (hs : s.card ≤ 2) :
      (∑ x, if ∀ i ∈ s, x i = b i then w x else 0) =
        ∏ i ∈ s, ∑ x, if x i = b i then w x else 0 := by
    have hcases : s.card = 0 ∨ s.card = 1 ∨ s.card = 2 := by omega
    rcases hcases with hz | ho | ht
    · obtain rfl := card_eq_zero.mp hz
      simp [htot]
    · obtain ⟨i,rfl⟩ := card_eq_one.mp ho
      simp
    · obtain ⟨i,j,hij,rfl⟩ := card_eq_two.mp ht
      simp only [Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp, forall_eq]
      rw [hmass (fun x => x i = b i ∧ x j = b j), pair_marginal i j (b i) (b j) hij, prod_insert (by simpa using hij)]
      simp [hmarg]
      norm_num
  have hmed₁ : (1/2 : ℝ) ≤ ∑ x, if ‖pt x‖ ≤ 2 then w x else 0 := by
    rw [hmass]
    have hA : ((univ : Finset (Fin 8)).filter fun a => ‖pt (code a)‖ ≤ 2) = univ := by
      ext a
      simp only [mem_filter,mem_univ,true_and,code_norm]
      split <;> norm_num
    rw [hA]
    norm_num
  have hmed₂ : (1/2 : ℝ) ≤ ∑ x, if 2 ≤ ‖pt x‖ then w x else 0 := by
    rw [hmass]
    have hA : ((univ : Finset (Fin 8)).filter fun a => 2 ≤ ‖pt (code a)‖) = univ.erase 0 := by
      ext a
      simp only [mem_filter,mem_erase,mem_univ,and_true,true_and,code_norm]
      split <;> simp_all
    rw [hA,card_erase_of_mem (mem_univ _)]
    norm_num
  have htail := h 7 2 (by decide) w hnon htot htwo norm
    (convexOn_norm convex_univ) lipschitzWith_one_norm 2 hmed₁ hmed₂ (7/4) (by norm_num)
  have hpos : 1 ≤ ((univ : Finset (Fin 8)).filter fun a => (7/4 : ℝ) < |‖pt (code a)‖-2|).card := by
    apply card_pos.mpr
    refine ⟨0,mem_filter.mpr ⟨mem_univ _,?_⟩⟩
    norm_num [code_norm]
  rw [hmass] at htail
  have hlo : (1:ℝ)/8 ≤ 2 * Real.exp (-((7/4 : ℝ)^2)) :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hpos) (by norm_num)).trans htail
  have he : 16 < Real.exp ((7/4 : ℝ)^2) := by
    have hl := Real.sum_le_exp_of_nonneg (show (0:ℝ) ≤ 3 by norm_num) 5
    have h16 : (16 : ℝ) < ∑ i ∈ range 5, (3 : ℝ)^i / (i.factorial : ℝ) := by norm_num [sum_range_succ]
    exact (h16.trans_le hl).trans (Real.exp_lt_exp.mpr (by norm_num))
  rw [Real.exp_neg, ← div_eq_mul_inv] at hlo
  have hh := (le_div_iff₀ (Real.exp_pos _)).mp hlo
  linarith
