import OMAStatements.S_mo_237441
import Mathlib

def OMA.e4_237441 (α : Type) : (Fin 4 → α) ≃ α × α × α × α where
  toFun f := (f 0, f 1, f 2, f 3)
  invFun x := ![x.1, x.2.1, x.2.2.1, x.2.2.2]
  left_inv f := by funext i; fin_cases i <;> rfl
  right_inv x := rfl

theorem OMA.sq_237441 {L : Type} [Fintype L] [DecidableEq L] :
    Fintype.card {f : Fin 4 → L // f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3} =
      Fintype.card L * ((Fintype.card L - 1) ^ 2 + (Fintype.card L - 1) * (Fintype.card L - 2) ^ 2) := by
  rw [Fintype.card_congr ((OMA.e4_237441 L).subtypeEquiv
    (p := fun f : Fin 4 → L => f 0 ≠ f 2 ∧ f 0 ≠ f 3 ∧ f 1 ≠ f 2 ∧ f 1 ≠ f 3)
    (q := fun x : L × L × L × L => x.1 ≠ x.2.2.1 ∧ x.1 ≠ x.2.2.2 ∧ x.2.1 ≠ x.2.2.1 ∧ x.2.1 ≠ x.2.2.2)
    (fun f => Iff.rfl))]
  rw [Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  have hcnt : ∀ s : Finset L, (∑ c : L, if c ∉ s then 1 else 0) = Fintype.card L - s.card := by
    intro s
    rw [Finset.sum_boole, Nat.cast_id]
    rw [show (Finset.univ.filter fun c : L => c ∉ s) = Finset.univ \ s by ext; simp]
    exact Finset.card_univ_diff s
  have inner : ∀ a b : L, (∑ c : L, ∑ e : L,
      if a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e then 1 else 0) =
      (Fintype.card L - ({a, b} : Finset L).card) ^ 2 := by
    intro a b
    have h : ∀ c e : L, (if a ≠ c ∧ a ≠ e ∧ b ≠ c ∧ b ≠ e then 1 else 0) =
        (if c ∉ ({a, b} : Finset L) then 1 else 0) * (if e ∉ ({a, b} : Finset L) then 1 else 0) := by
      intro c e
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
      by_cases h1 : a = c <;> by_cases h2 : a = e <;> by_cases h3 : b = c <;> by_cases h4 : b = e <;>
        simp_all [eq_comm]
    simp_rw [h, ← Finset.sum_mul_sum, hcnt, sq]
  simp_rw [inner]
  have hb : ∀ a : L, (∑ b : L, (Fintype.card L - ({a, b} : Finset L).card) ^ 2) =
      (Fintype.card L - 1) ^ 2 + (Fintype.card L - 1) * (Fintype.card L - 2) ^ 2 := by
    intro a
    rw [Fintype.sum_eq_add_sum_compl a]
    have e1 : ({a, a} : Finset L).card = 1 := by simp
    rw [e1]
    have e2 : ∀ b ∈ ({a}ᶜ : Finset L), (Fintype.card L - ({a, b} : Finset L).card) ^ 2 =
        (Fintype.card L - 2) ^ 2 := by
      intro b hb
      rw [Finset.card_pair]
      simpa [eq_comm] using hb
    rw [Finset.sum_congr rfl e2, Finset.sum_const, Finset.card_compl, Finset.card_singleton, smul_eq_mul]
  simp_rw [hb]
  rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

theorem OMA.sqf_237441 (d : ℕ) :
    (d + 2) * ((d + 2 - 1) ^ 2 + (d + 2 - 1) * (d + 2 - 2) ^ 2) =
      2 * (d + 2).choose 2 + 12 * (d + 2).choose 3 + 24 * (d + 2).choose 4 := by
  rcases d with _ | n
  · decide
  · have h2 := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 2
    have h3 := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 3
    have h4 := Nat.descFactorial_eq_factorial_mul_choose (n + 3) 4
    have d2 : (n + 3).descFactorial 2 = (n + 3) * (n + 2) := by
      simp [Nat.descFactorial_succ]; ring
    have d3 : (n + 3).descFactorial 3 = (n + 3) * (n + 2) * (n + 1) := by
      simp [Nat.descFactorial_succ]; ring
    have d4 : (n + 3).descFactorial 4 = (n + 3) * (n + 2) * (n + 1) * n := by
      simp [Nat.descFactorial_succ]; ring
    rw [d2] at h2; rw [d3] at h3; rw [d4] at h4
    simp only [Nat.factorial, Nat.succ_eq_add_one] at h2 h3 h4
    rw [show n + 1 + 2 = n + 3 by ring, show n + 3 - 1 = n + 2 by omega, show n + 3 - 2 = n + 1 by omega]
    nlinarith [h2, h3, h4]

theorem OMA.rsum_237441 (N : ℕ) :
    (∑ a ∈ Finset.range N, a * ∑ c ∈ Finset.range a, c) = 2 * N.choose 3 + 3 * N.choose 4 := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_id, ← Nat.choose_two_right,
      Nat.choose_succ_succ' N 2, Nat.choose_succ_succ' N 3]
    have h := Nat.choose_succ_right_eq N 2
    rcases Nat.lt_or_ge N 2 with hN | hN
    · have : N.choose 2 = 0 := Nat.choose_eq_zero_of_lt hN
      have : N.choose 3 = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [*]
    · obtain ⟨n, rfl⟩ : ∃ n, N = n + 2 := ⟨N - 2, by omega⟩
      rw [show n + 2 - 2 = n by omega] at h
      nlinarith [h]

theorem OMA.rfin_237441 (N : ℕ) :
    Fintype.card {g : Fin 4 → Fin N // g 1 < g 0 ∧ g 3 < g 2 ∧ g 2 < g 0} =
      ∑ a ∈ Finset.range N, a * ∑ c ∈ Finset.range a, c := by
  rw [Fintype.card_congr ((OMA.e4_237441 (Fin N)).subtypeEquiv
    (p := fun g : Fin 4 → Fin N => g 1 < g 0 ∧ g 3 < g 2 ∧ g 2 < g 0)
    (q := fun x : Fin N × Fin N × Fin N × Fin N => x.2.1 < x.1 ∧ x.2.2.2 < x.2.2.1 ∧ x.2.2.1 < x.1)
    (fun f => Iff.rfl))]
  rw [Fintype.card_subtype, Finset.card_filter]
  simp only [Fintype.sum_prod_type]
  have hlt : ∀ a : Fin N, (Finset.univ.filter fun x : Fin N => x < a).card = a := by
    intro a
    rw [show (Finset.univ.filter fun x : Fin N => x < a) = Finset.Iio a by ext; simp]
    exact Fin.card_Iio a
  have hT : ∀ a : Fin N, (∑ c : Fin N, if c < a then (c : ℕ) else 0) = ∑ c ∈ Finset.range a, c := by
    intro a
    rw [← Finset.sum_filter, show (Finset.univ.filter fun x : Fin N => x < a) = Finset.Iio a by ext; simp]
    refine (Finset.sum_map (Finset.Iio a) Fin.valEmbedding (fun x : ℕ => x)).symm.trans ?_
    rw [Fin.map_valEmbedding_Iio, Nat.Iio_eq_range]
  have inner : ∀ a b c : Fin N, (∑ e : Fin N, if b < a ∧ e < c ∧ c < a then 1 else 0) =
      if b < a ∧ c < a then (c : ℕ) else 0 := by
    intro a b c
    by_cases h : b < a ∧ c < a
    · rw [if_pos h]
      simp only [h.1, h.2, true_and, and_true]
      rw [Finset.sum_boole, Nat.cast_id, hlt]
    · rw [if_neg h]
      apply Finset.sum_eq_zero
      intro e _
      rw [if_neg]
      tauto
  simp_rw [inner]
  have mid : ∀ a b : Fin N, (∑ c : Fin N, if b < a ∧ c < a then (c : ℕ) else 0) =
      if b < a then ∑ c ∈ Finset.range a, c else 0 := by
    intro a b
    by_cases h : b < a
    · simp only [h, true_and, if_true]
      exact hT a
    · simp [h]
  simp_rw [mid]
  have outer : ∀ a : Fin N, (∑ b : Fin N, if b < a then ∑ c ∈ Finset.range a, c else 0) =
      (a : ℕ) * ∑ c ∈ Finset.range a, c := by
    intro a
    rw [← Finset.sum_filter, Finset.sum_const, hlt, smul_eq_mul]
  simp_rw [outer]
  exact Fin.sum_univ_eq_sum_range (fun a => a * ∑ c ∈ Finset.range a, c) N

theorem OMA.round_237441 {L : Type} [Fintype L] [DecidableEq L] (k : L → ℕ) (hk : Function.Injective k) :
    Fintype.card {f : Fin 4 → L // k (f 0) < k (f 1) ∧ k (f 2) < k (f 3) ∧ k (f 0) < k (f 2)} =
      2 * (Fintype.card L).choose 3 + 3 * (Fintype.card L).choose 4 := by
  let _ : LinearOrder L := LinearOrder.lift' k hk
  let e : Fin (Fintype.card L) ≃o L := Fintype.orderIsoFinOfCardEq L rfl
  rw [← OMA.rsum_237441, ← OMA.rfin_237441]
  apply Fintype.card_congr
  refine Equiv.subtypeEquiv (Equiv.arrowCongr (Equiv.refl _) (e.symm.toEquiv.trans Fin.revPerm)) ?_
  intro f
  simp only [Equiv.arrowCongr_apply, Equiv.coe_refl, Function.comp_apply, Equiv.refl_symm,
    id_eq, Equiv.trans_apply, Fin.revPerm_apply, Fin.rev_lt_rev]
  change _ ↔ e.symm (f 0) < e.symm (f 1) ∧ e.symm (f 2) < e.symm (f 3) ∧ e.symm (f 0) < e.symm (f 2)
  simp only [OrderIso.lt_iff_lt]
  exact Iff.rfl

theorem OMA.lc_237441 {m : ℕ} (d : ℕ) (S : Finset (Fin m)) (hS : S.card = d + 2) :
    Fintype.card (OMA.S_mo_237441.LocalCircuit d S) = d + 2 := by
  unfold OMA.S_mo_237441.LocalCircuit
  rw [Fintype.card_subtype]
  rw [show (Finset.univ.filter fun U : Finset (Fin m) => U ⊆ S ∧ U.card = d + 1) = S.powersetCard (d + 1) by
    ext U; simp [Finset.mem_powersetCard]]
  rw [Finset.card_powersetCard, hS, Nat.choose_succ_self_right]

theorem OMA.solution : type_of% @OMA.S_mo_237441.main := by
  intro m d _ key hkey
  constructor
  · rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    rw [Finset.sum_congr rfl (fun S _ => by
      rw [OMA.sq_237441, OMA.lc_237441 d S.val S.prop, OMA.sqf_237441 d])]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin, smul_eq_mul]
  · rw [Nat.card_eq_fintype_card, Fintype.card_sigma]
    rw [Finset.sum_congr rfl (fun S _ => by
      rw [OMA.round_237441 (fun U : OMA.S_mo_237441.LocalCircuit d S.val => key U.val)
        (fun U V h => Subtype.ext (hkey h)), OMA.lc_237441 d S.val S.prop])]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_finset_len, Fintype.card_fin, smul_eq_mul]
