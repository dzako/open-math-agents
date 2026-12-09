import OMAStatements.S_mo_423090

/-!
# Proof of Joint Permutation Distributions from Marginals and Agreement Matrix (MO 423090)

This file proves `OMA.S_mo_423090.main` in three parts:
1. For balanced `n × n` matrices (`n ≥ 2`), the canonical tensor `Q` satisfies the
   margin and diagonal constraints, uniquely minimizes squared Frobenius energy by
   orthogonality, matches the explicit joint weight `weight A` on `Perm n × Perm n`,
   gives `weight A` as the unique minimum-norm affine fit, satisfies positivity under
   `(n - 1) * 3 * n * ε < 1`, and checks the `thin` boundary construction.
2. For any feasible `(A 0, A 1, A 2)`, averaging positive witnesses over all viable pairs
   constructs a maximum-support `Lift` `(x, z, t)` pointing out all viable atoms, and any
   `Lift` maximizing `∑ z` recovers a full-support `Law`.
3. For relative-permutation networks on `Fin v → Perm n`, independence on distinct edges
   yields `mean (density S H) = 1`, exact edge marginals `1 / n + H e i l`, and positivity
   when `n * (n - 1) * ∑ e ∈ S, δ e < 1`.
-/

namespace OMA.P_mo_423090

open scoped BigOperators
open Finset OMA.S_mo_423090

section PermCounting

private lemma perm_card_pos (n : ℕ) : 0 < (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
  exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n))

private lemma perm_filter_one_eq {n : ℕ} (i l₁ l₂ : Fin n) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l₁).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l₂).card := by
  let τ := Equiv.swap l₁ l₂
  refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    simp [τ, Equiv.Perm.mul_apply, hσ]
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨τ⁻¹ * σ, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hσ]
    simp [τ]

private lemma card_perm_apply_eq {n : ℕ} (hn : 0 < n) (i l : Fin n) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (n : ℝ) := by
  have hsum : ∑ b : Fin n,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = b).card =
      Fintype.card (Equiv.Perm (Fin n)) := by
    calc ∑ b : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = b).card
      _ = ∑ b : Fin n, ∑ σ : Equiv.Perm (Fin n), if σ i = b then 1 else 0 := by
        simp only [Finset.card_filter]
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ b : Fin n, if σ i = b then 1 else 0 := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), 1 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        simp
      _ = Fintype.card (Equiv.Perm (Fin n)) := by simp
  have hconst : ∑ b : Fin n,
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = b).card =
      n * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l).card := by
    calc ∑ b : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = b).card
      _ = ∑ _b : Fin n, (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l).card := by
        refine Finset.sum_congr rfl fun b _ => perm_filter_one_eq i b l
      _ = n * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l).card := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin]
  have hnat : n * (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l).card =
      Fintype.card (Equiv.Perm (Fin n)) := hconst.symm.trans hsum
  have hreal : (n : ℝ) * ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    exact_mod_cast hnat
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  exact (eq_div_iff hn0).mpr (by linarith)

private lemma perm_filter_two_eq {n : ℕ} {i j l₁ b₁ l₂ b₂ : Fin n}
    (hlb₁ : l₁ ≠ b₁) (hlb₂ : l₂ ≠ b₂) :
    (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l₁ ∧ σ j = b₁).card =
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l₂ ∧ σ j = b₂).card := by
  let τ₁ := Equiv.swap l₁ l₂
  let τ₂ := Equiv.swap (τ₁ b₁) b₂
  let τ := τ₂ * τ₁
  have hτ₁_ne : τ₁ b₁ ≠ l₂ := by
    intro h
    apply hlb₁
    have : τ₁ b₁ = τ₁ l₁ := by simpa [τ₁] using h
    exact (τ₁.injective this).symm
  have hτ_l : τ l₁ = l₂ := by
    simp only [τ, τ₂, τ₁, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
    exact Equiv.swap_apply_of_ne_of_ne (Ne.symm hτ₁_ne) hlb₂
  have hτ_b : τ b₁ = b₂ := by
    simp only [τ, τ₂, Equiv.Perm.mul_apply, Equiv.swap_apply_left]
  refine Finset.card_bij (fun σ _ => τ * σ) ?_ ?_ ?_
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
    exact ⟨by simp [Equiv.Perm.mul_apply, hσ.1, hτ_l], by simp [Equiv.Perm.mul_apply, hσ.2, hτ_b]⟩
  · intro σ₁ _ σ₂ _ h
    exact mul_left_cancel h
  · intro σ hσ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hσ
    refine ⟨τ⁻¹ * σ, ?_, by simp⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.Perm.mul_apply, hσ.1, hσ.2]
    exact ⟨by simp [← hτ_l], by simp [← hτ_b]⟩

private lemma card_perm_apply_two_eq {n : ℕ} (hn : 2 ≤ n) {i j l b : Fin n}
    (hij : i ≠ j) (hlb : l ≠ b) :
    ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l ∧ σ j = b).card : ℝ) =
      (Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((n : ℝ) * ((n : ℝ) - 1)) := by
  let c := (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l ∧ σ j = b).card
  have hsum : ∑ p : Fin n × Fin n, (if p.1 ≠ p.2 then
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = p.1 ∧ σ j = p.2).card else 0) =
      Fintype.card (Equiv.Perm (Fin n)) := by
    calc ∑ p : Fin n × Fin n, (if p.1 ≠ p.2 then
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = p.1 ∧ σ j = p.2).card else 0)
      _ = ∑ p : Fin n × Fin n, ∑ σ : Equiv.Perm (Fin n),
            if p.1 ≠ p.2 ∧ σ i = p.1 ∧ σ j = p.2 then 1 else 0 := by
        refine Finset.sum_congr rfl fun p _ => ?_
        by_cases hp : p.1 ≠ p.2
        · rw [if_pos hp, Finset.card_filter]
          refine Finset.sum_congr rfl fun σ _ => by simp [hp]
        · simp [hp]
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ p : Fin n × Fin n,
            if p.1 ≠ p.2 ∧ σ i = p.1 ∧ σ j = p.2 then 1 else 0 := Finset.sum_comm
      _ = ∑ σ : Equiv.Perm (Fin n), 1 := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        have hne : σ i ≠ σ j := fun h => hij (σ.injective h)
        rw [Finset.sum_eq_single (σ i, σ j)]
        · simp [hne]
        · intro p _ hp
          have : ¬(p.1 ≠ p.2 ∧ σ i = p.1 ∧ σ j = p.2) := fun ⟨_, h1, h2⟩ =>
            hp (Prod.ext h1.symm h2.symm)
          simp [this]
        · intro hnot
          exfalso
          exact hnot (Finset.mem_univ _)
      _ = Fintype.card (Equiv.Perm (Fin n)) := by simp
  have hcard_pairs : (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card = n * (n - 1) := by
    rw [Finset.card_filter]
    calc ∑ p : Fin n × Fin n, (if p.1 ≠ p.2 then 1 else 0)
      _ = ∑ a : Fin n, ∑ b : Fin n, (if a ≠ b then 1 else 0) := Fintype.sum_prod_type _
      _ = ∑ a : Fin n, (Finset.univ.erase a).card := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
        congr 1; ext b; simp [Finset.mem_erase, ne_comm]
      _ = n * (n - 1) := by
        simp [Finset.card_erase_of_mem, Finset.card_univ, Fintype.card_fin]
  have hconst : ∑ p : Fin n × Fin n, (if p.1 ≠ p.2 then
      (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = p.1 ∧ σ j = p.2).card else 0) =
      n * (n - 1) * c := by
    calc ∑ p : Fin n × Fin n, (if p.1 ≠ p.2 then
          (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = p.1 ∧ σ j = p.2).card else 0)
      _ = ∑ p : Fin n × Fin n, (if p.1 ≠ p.2 then c else 0) := by
        refine Finset.sum_congr rfl fun p _ => ?_
        split_ifs with hp
        · exact perm_filter_two_eq hp hlb
        · rfl
      _ = (Finset.univ.filter fun p : Fin n × Fin n => p.1 ≠ p.2).card * c := by
        rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul]
      _ = n * (n - 1) * c := by rw [hcard_pairs]
  have hnat : n * (n - 1) * c = Fintype.card (Equiv.Perm (Fin n)) := hconst.symm.trans hsum
  have hreal : (n : ℝ) * ((n : ℝ) - 1) * (c : ℝ) = (Fintype.card (Equiv.Perm (Fin n)) : ℝ) := by
    have h1 : ((n * (n - 1) * c : ℕ) : ℝ) = ((Fintype.card (Equiv.Perm (Fin n)) : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub (by omega : 1 ≤ n)] at h1
    exact h1
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  exact (eq_div_iff (mul_ne_zero hn0 hn1)).mpr (by linarith)

private lemma sum_perm_apply {n : ℕ} (hn : 0 < n) (i : Fin n) (f : Fin n → ℝ) :
    ∑ σ : Equiv.Perm (Fin n), f (σ i) =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (n : ℝ)) * ∑ l : Fin n, f l := by
  calc ∑ σ : Equiv.Perm (Fin n), f (σ i)
    _ = ∑ σ : Equiv.Perm (Fin n), ∑ l : Fin n, (if σ i = l then f l else 0) := by
      refine Finset.sum_congr rfl fun σ _ => ?_
      simp
    _ = ∑ l : Fin n, ∑ σ : Equiv.Perm (Fin n), (if σ i = l then f l else 0) := Finset.sum_comm
    _ = ∑ l : Fin n, ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l).card : ℝ) * f l := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    _ = ∑ l : Fin n, ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (n : ℝ)) * f l := by
      refine Finset.sum_congr rfl fun l _ => by rw [card_perm_apply_eq hn i l]
    _ = ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) / (n : ℝ)) * ∑ l : Fin n, f l := by
      rw [← Finset.mul_sum]

private lemma sum_perm_if_apply_score {n : ℕ} (hn : 2 ≤ n)
    (H : Fin n → Fin n → ℝ)
    (hrow : ∀ j, ∑ b, H j b = 0) (hcol : ∀ b, ∑ j, H j b = 0)
    (i l : Fin n) :
    ∑ σ : Equiv.Perm (Fin n), (if σ i = l then ∑ j, H j (σ j) else 0) =
      ((Fintype.card (Equiv.Perm (Fin n)) : ℝ) / ((n : ℝ) - 1)) * H i l := by
  let P : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hswap : ∑ σ : Equiv.Perm (Fin n), (if σ i = l then ∑ j, H j (σ j) else 0) =
      ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), if σ i = l then H j (σ j) else 0 := by
    calc ∑ σ : Equiv.Perm (Fin n), (if σ i = l then ∑ j, H j (σ j) else 0)
      _ = ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, (if σ i = l then H j (σ j) else 0) := by
        refine Finset.sum_congr rfl fun σ _ => ?_
        split_ifs <;> simp
      _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), (if σ i = l then H j (σ j) else 0) :=
        Finset.sum_comm
  rw [hswap]
  have hterm : ∀ j : Fin n,
      (∑ σ : Equiv.Perm (Fin n), if σ i = l then H j (σ j) else 0) =
        if j = i then (P / (n : ℝ)) * H i l
        else -(P / ((n : ℝ) * ((n : ℝ) - 1))) * H j l := by
    intro j
    by_cases hji : j = i
    · subst hji
      simp only [↓reduceIte]
      calc ∑ σ : Equiv.Perm (Fin n), (if σ j = l then H j (σ j) else 0)
        _ = ∑ σ : Equiv.Perm (Fin n), (if σ j = l then H j l else 0) := by
          refine Finset.sum_congr rfl fun σ _ => by split_ifs with h <;> simp [h]
        _ = ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ j = l).card : ℝ) * H j l := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
        _ = (P / (n : ℝ)) * H j l := by rw [card_perm_apply_eq (by omega) j l]
    · simp only [hji, ↓reduceIte]
      have hsplit : ∑ σ : Equiv.Perm (Fin n), (if σ i = l then H j (σ j) else 0) =
          ∑ b : Fin n, if l ≠ b then
            ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l ∧ σ j = b).card : ℝ) * H j b
          else 0 := by
        calc ∑ σ : Equiv.Perm (Fin n), (if σ i = l then H j (σ j) else 0)
          _ = ∑ σ : Equiv.Perm (Fin n), ∑ b : Fin n,
                if l ≠ b ∧ σ i = l ∧ σ j = b then H j b else 0 := by
            refine Finset.sum_congr rfl fun σ _ => ?_
            by_cases hi : σ i = l
            · rw [Finset.sum_eq_single (σ j)]
              · have hne : l ≠ σ j := fun h => hji (σ.injective (h.symm.trans hi.symm))
                simp [hi, hne]
              · intro b _ hb
                simp [Ne.symm hb]
              · intro hnot; exfalso; exact hnot (Finset.mem_univ _)
            · simp [hi]
          _ = ∑ b : Fin n, ∑ σ : Equiv.Perm (Fin n),
                if l ≠ b ∧ σ i = l ∧ σ j = b then H j b else 0 := Finset.sum_comm
          _ = ∑ b : Fin n, if l ≠ b then
                ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l ∧ σ j = b).card : ℝ) * H j b
              else 0 := by
            refine Finset.sum_congr rfl fun b _ => ?_
            by_cases hlb : l ≠ b
            · rw [if_pos hlb, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
              have hflt : (Finset.univ.filter fun σ : Equiv.Perm (Fin n) => l ≠ b ∧ σ i = l ∧ σ j = b) =
                  Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l ∧ σ j = b := by
                ext σ; simp [hlb]
              rw [hflt]
            · simp [hlb]
      rw [hsplit]
      have hcard_eq : (∑ b : Fin n, if l ≠ b then
          ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l ∧ σ j = b).card : ℝ) * H j b
          else 0) =
          (P / ((n : ℝ) * ((n : ℝ) - 1))) * ∑ b : Fin n, (if l ≠ b then H j b else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b _ => ?_
        split_ifs with hlb
        · rw [card_perm_apply_two_eq hn (Ne.symm hji) hlb]
        · simp
      rw [hcard_eq]
      have hsum_b : (∑ b : Fin n, if l ≠ b then H j b else 0) = -H j l := by
        have h1 : (∑ b : Fin n, H j b) = H j l + ∑ b : Fin n, (if l ≠ b then H j b else 0) := by
          have hs := Finset.add_sum_erase Finset.univ (fun b => H j b) (Finset.mem_univ l)
          rw [← hs]
          congr 1
          rw [← Finset.sum_filter]
          refine Finset.sum_congr ?_ (fun _ _ => rfl)
          ext b
          simp [Finset.mem_erase, ne_comm]
        rw [hrow j] at h1
        linarith
      rw [hsum_b]
      ring
  calc ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), (if σ i = l then H j (σ j) else 0)
    _ = ∑ j : Fin n, (if j = i then (P / (n : ℝ)) * H i l
          else -(P / ((n : ℝ) * ((n : ℝ) - 1))) * H j l) := by
      refine Finset.sum_congr rfl fun j _ => hterm j
    _ = (P / (n : ℝ)) * H i l +
          ∑ j : Fin n, (if j ≠ i then -(P / ((n : ℝ) * ((n : ℝ) - 1))) * H j l else 0) := by
      have hs := Finset.add_sum_erase Finset.univ
        (fun j => if j = i then (P / (n : ℝ)) * H i l
          else -(P / ((n : ℝ) * ((n : ℝ) - 1))) * H j l) (Finset.mem_univ i)
      rw [← hs]
      simp only [↓reduceIte]
      congr 1
      have hfilt : ∑ j ∈ Finset.univ.erase i, (if j = i then (P / (n : ℝ)) * H i l
            else -(P / ((n : ℝ) * ((n : ℝ) - 1))) * H j l) =
          ∑ j : Fin n, (if j ≠ i then -(P / ((n : ℝ) * ((n : ℝ) - 1))) * H j l else 0) := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ fun j hj => by
          have hj' : j ≠ i := (Finset.mem_filter.mp hj).2
          simp [hj']
        ext j; simp [Finset.mem_erase]
      rw [hfilt]
    _ = (P / (n : ℝ)) * H i l +
          (-(P / ((n : ℝ) * ((n : ℝ) - 1)))) * (-H i l) := by
      congr 1
      have hneg : ∑ j : Fin n, (if j ≠ i then -(P / ((n : ℝ) * ((n : ℝ) - 1))) * H j l else 0) =
          (-(P / ((n : ℝ) * ((n : ℝ) - 1)))) * ∑ j : Fin n, (if j ≠ i then H j l else 0) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by split_ifs <;> ring
      rw [hneg]
      congr 1
      have h1 : (∑ j : Fin n, H j l) = H i l + ∑ j : Fin n, (if j ≠ i then H j l else 0) := by
        have hs := Finset.add_sum_erase Finset.univ (fun j => H j l) (Finset.mem_univ i)
        rw [← hs]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext j
        simp [Finset.mem_erase]
      rw [hcol l] at h1
      linarith
    _ = (P / ((n : ℝ) - 1)) * H i l := by
      field_simp [hn0, hn1]
      ring

end PermCounting

section Part1

private lemma balanced_center_sums {n : ℕ} (hn : 0 < n) {A : PermTensor.Square n}
    (hA : PermTensor.Balanced A) :
    (∀ i, ∑ l, PermTensor.center A i l = 0) ∧
    (∀ l, ∑ i, PermTensor.center A i l = 0) := by
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  constructor
  · intro i
    simp only [PermTensor.center, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hA.row i]
    field_simp [hn0]
    simp
  · intro l
    simp only [PermTensor.center, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, hA.col l]
    field_simp [hn0]
    simp

private lemma canonical_hasMargins {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → PermTensor.Square n)
    (hA : ∀ c, PermTensor.Balanced (A c)) :
    PermTensor.HasMargins (A 0) (A 1) (A 2) (PermTensor.canonical (A 0) (A 1) (A 2)) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  obtain ⟨hr0, hc0⟩ := balanced_center_sums (by omega) (hA 0)
  obtain ⟨hr1, hc1⟩ := balanced_center_sums (by omega) (hA 1)
  obtain ⟨hr2, hc2⟩ := balanced_center_sums (by omega) (hA 2)
  have hker_sum_l : ∀ b, ∑ l : Fin n, PermTensor.kernel l b = 0 := by
    intro b
    simp only [PermTensor.kernel, Finset.sum_sub_distrib, Finset.sum_ite_eq', Finset.mem_univ,
      ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
    simp
  have hker_sum_b : ∀ l, ∑ b : Fin n, PermTensor.kernel l b = 0 := by
    intro l
    simp only [PermTensor.kernel, Finset.sum_sub_distrib, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hn0]
    simp
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro l j b
    simp only [PermTensor.canonical, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have s0 : ∑ i : Fin n, PermTensor.center (A 0) i l * (n : ℝ)⁻¹ = 0 := by
      rw [← Finset.sum_mul, hc0 l, zero_mul]
    have s2 : ∑ i : Fin n, PermTensor.center (A 2) i j / ((n : ℝ) - 1) * PermTensor.kernel l b = 0 := by
      rw [← Finset.sum_mul, ← Finset.sum_div, hc2 j, zero_div, zero_mul]
    rw [s0, s2]
    simp only [PermTensor.center, add_zero]
    field_simp [hn0]
    ring
  · intro i j b
    simp only [PermTensor.canonical, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have s0 : ∑ l : Fin n, PermTensor.center (A 0) i l * (n : ℝ)⁻¹ = 0 := by
      rw [← Finset.sum_mul, hr0 i, zero_mul]
    have s2 : ∑ l : Fin n, PermTensor.center (A 2) i j / ((n : ℝ) - 1) * PermTensor.kernel l b = 0 := by
      rw [← Finset.mul_sum, hker_sum_l b, mul_zero]
    rw [s0, s2]
    simp only [PermTensor.center, add_zero]
    field_simp [hn0]
    ring
  · intro i l b
    simp only [PermTensor.canonical, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have s1 : ∑ j : Fin n, PermTensor.center (A 1) j b * (n : ℝ)⁻¹ = 0 := by
      rw [← Finset.sum_mul, hc1 b, zero_mul]
    have s2 : ∑ j : Fin n, PermTensor.center (A 2) i j / ((n : ℝ) - 1) * PermTensor.kernel l b = 0 := by
      rw [← Finset.sum_mul, ← Finset.sum_div, hr2 i, zero_div, zero_mul]
    rw [s1, s2]
    simp only [PermTensor.center, add_zero]
    field_simp [hn0]
    ring
  · intro i l j
    simp only [PermTensor.canonical, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have s1 : ∑ b : Fin n, PermTensor.center (A 1) j b * (n : ℝ)⁻¹ = 0 := by
      rw [← Finset.sum_mul, hr1 j, zero_mul]
    have s2 : ∑ b : Fin n, PermTensor.center (A 2) i j / ((n : ℝ) - 1) * PermTensor.kernel l b = 0 := by
      rw [← Finset.mul_sum, hker_sum_b l, mul_zero]
    rw [s1, s2]
    simp only [PermTensor.center, add_zero]
    field_simp [hn0]
    ring
  · intro i j
    simp only [PermTensor.canonical, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have s0 : ∑ l : Fin n, PermTensor.center (A 0) i l * (n : ℝ)⁻¹ = 0 := by
      rw [← Finset.sum_mul, hr0 i, zero_mul]
    have s1 : ∑ l : Fin n, PermTensor.center (A 1) j l * (n : ℝ)⁻¹ = 0 := by
      rw [← Finset.sum_mul, hr1 j, zero_mul]
    have s2 : ∑ l : Fin n, PermTensor.center (A 2) i j / ((n : ℝ) - 1) * PermTensor.kernel l l =
        PermTensor.center (A 2) i j := by
      rw [← Finset.mul_sum]
      have hk : ∑ l : Fin n, PermTensor.kernel l l = (n : ℝ) - 1 := by
        simp only [PermTensor.kernel, ↓reduceIte, Finset.sum_const, Finset.card_univ,
          Fintype.card_fin, nsmul_eq_mul]
        field_simp [hn0]
      rw [hk]
      field_simp [hn1]
    rw [s0, s1, s2]
    simp only [PermTensor.center, add_zero]
    field_simp [hn0]
    ring

private lemma canonical_energy_min {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → PermTensor.Square n)
    (hA : ∀ c, PermTensor.Balanced (A c))
    {U : PermTensor.Tensor n} (hU : PermTensor.HasMargins (A 0) (A 1) (A 2) U) :
    PermTensor.energy (PermTensor.canonical (A 0) (A 1) (A 2)) ≤ PermTensor.energy U ∧
      (PermTensor.energy U = PermTensor.energy (PermTensor.canonical (A 0) (A 1) (A 2)) ↔
        U = PermTensor.canonical (A 0) (A 1) (A 2)) := by
  let Q := PermTensor.canonical (A 0) (A 1) (A 2)
  have hQ := canonical_hasMargins hn A hA
  let D : PermTensor.Tensor n := fun i l j b => U i l j b - Q i l j b
  have hD_first : ∀ l j b, ∑ i, D i l j b = 0 := fun l j b => by
    change ∑ i, (U i l j b - Q i l j b) = 0
    rw [Finset.sum_sub_distrib, hU.sum_first, hQ.sum_first, sub_self]
  have hD_third : ∀ i l b, ∑ j, D i l j b = 0 := fun i l b => by
    change ∑ j, (U i l j b - Q i l j b) = 0
    rw [Finset.sum_sub_distrib, hU.sum_third, hQ.sum_third, sub_self]
  have hD_fourth : ∀ i l j, ∑ b, D i l j b = 0 := fun i l j => by
    change ∑ b, (U i l j b - Q i l j b) = 0
    rw [Finset.sum_sub_distrib, hU.sum_fourth, hQ.sum_fourth, sub_self]
  have hD_diag : ∀ i j, ∑ l, D i l j l = 0 := fun i j => by
    change ∑ l, (U i l j l - Q i l j l) = 0
    rw [Finset.sum_sub_distrib, hU.diagonal, hQ.diagonal, sub_self]
  have hD_lb : ∀ i j, ∑ l, ∑ b, D i l j b = 0 := fun i j => by
    simp only [hD_fourth, Finset.sum_const_zero]
  have horth : ∑ i, ∑ j, ∑ l, ∑ b, Q i l j b * D i l j b = 0 := by
    have h0 : ∑ i, ∑ j, ∑ l, ∑ b, ((n : ℝ)⁻¹ ^ 2 * D i l j b) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ =>
        Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.mul_sum, hD_fourth, mul_zero]
    have h1 : ∑ i, ∑ j, ∑ l, ∑ b, ((PermTensor.center (A 0) i l * (n : ℝ)⁻¹) * D i l j b) = 0 := by
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => Finset.sum_eq_zero fun j _ => ?_
      rw [← Finset.mul_sum, hD_fourth, mul_zero]
    have h2 : ∑ i, ∑ j, ∑ l, ∑ b, ((PermTensor.center (A 1) j b * (n : ℝ)⁻¹) * D i l j b) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun b _ => ?_
      rw [← Finset.mul_sum, hD_first, mul_zero]
    have h3 : ∑ i, ∑ j, ∑ l, ∑ b,
        ((PermTensor.center (A 2) i j / ((n : ℝ) - 1) * PermTensor.kernel l b) * D i l j b) = 0 := by
      refine Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => ?_
      have hker : ∑ l, ∑ b, PermTensor.kernel l b * D i l j b = 0 := by
        simp only [PermTensor.kernel, sub_mul, Finset.sum_sub_distrib]
        have ha : ∑ l, ∑ b, (if l = b then (1 : ℝ) else 0) * D i l j b = 0 := by
          trans ∑ l, D i l j l
          · refine Finset.sum_congr rfl fun l _ => ?_
            rw [Finset.sum_eq_single l]
            · simp
            · intro b _ hb; simp [Ne.symm hb]
            · intro hnot; exfalso; exact hnot (Finset.mem_univ _)
          · exact hD_diag i j
        have hb : ∑ l, ∑ b, (n : ℝ)⁻¹ * D i l j b = 0 := by
          simp only [← Finset.mul_sum, hD_lb, mul_zero]
        rw [ha, hb, sub_zero]
      calc ∑ l, ∑ b, (PermTensor.center (A 2) i j / ((n : ℝ) - 1) * PermTensor.kernel l b) * D i l j b
        _ = (PermTensor.center (A 2) i j / ((n : ℝ) - 1)) * ∑ l, ∑ b, PermTensor.kernel l b * D i l j b := by
          simp only [mul_assoc, ← Finset.mul_sum]
        _ = 0 := by rw [hker, mul_zero]
    calc ∑ i, ∑ j, ∑ l, ∑ b, Q i l j b * D i l j b
      _ = ∑ i, ∑ j, ∑ l, ∑ b,
          (((n : ℝ)⁻¹ ^ 2 * D i l j b +
            (PermTensor.center (A 0) i l * (n : ℝ)⁻¹) * D i l j b) +
           ((PermTensor.center (A 1) j b * (n : ℝ)⁻¹) * D i l j b +
            (PermTensor.center (A 2) i j / ((n : ℝ) - 1) * PermTensor.kernel l b) * D i l j b)) := by
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun b _ => ?_
        simp only [Q, PermTensor.canonical]
        ring
      _ = 0 := by
        simp only [Finset.sum_add_distrib, h0, h1, h2, h3, add_zero]
  have hpyth : PermTensor.energy U = PermTensor.energy Q + PermTensor.energy D := by
    have hpt : ∀ i l j b, U i l j b ^ 2 = Q i l j b ^ 2 + 2 * (Q i l j b * D i l j b) + D i l j b ^ 2 := by
      intro i l j b
      have : U i l j b = Q i l j b + D i l j b := by simp [D]
      rw [this]; ring
    simp only [PermTensor.energy, hpt, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
  have hD_nonneg : 0 ≤ PermTensor.energy D := by
    refine Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · linarith
  · constructor
    · intro heq
      have hD0 : PermTensor.energy D = 0 := by linarith
      have hpt0 : ∀ i l j b, D i l j b = 0 := by
        have h1 : ∀ i ∈ Finset.univ, ∑ j, ∑ l, ∑ b, D i l j b ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg fun i _ =>
            Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
              Finset.sum_nonneg fun _ _ => sq_nonneg _).mp hD0
        intro i l j b
        have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _).mp
          (h1 i (Finset.mem_univ _)) j (Finset.mem_univ _)
        have h3 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ =>
          Finset.sum_nonneg fun _ _ => sq_nonneg _).mp h2 l (Finset.mem_univ _)
        have h4 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp h3 b (Finset.mem_univ _)
        exact sq_eq_zero_iff.mp h4
      ext i l j b
      exact sub_eq_zero.mp (hpt0 i l j b)
    · intro hUQ
      rw [hUQ]

private def channelPairEquiv {n : ℕ} (c₁ c₂ : Fin 3) (_hc : c₁ ≠ c₂) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
  match c₁, c₂ with
  | ⟨0, _⟩, ⟨1, _⟩ => Equiv.refl _
  | ⟨0, _⟩, ⟨2, _⟩ =>
    { toFun := fun u => (u.1, u.2⁻¹ * u.1), invFun := fun u => (u.1, u.1 * u.2⁻¹),
      left_inv := fun ⟨a, b⟩ => by ext <;> simp,
      right_inv := fun ⟨a, c⟩ => by ext <;> simp }
  | ⟨1, _⟩, ⟨0, _⟩ =>
    { toFun := fun u => (u.2, u.1), invFun := fun u => (u.2, u.1),
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
  | ⟨1, _⟩, ⟨2, _⟩ =>
    { toFun := fun u => (u.2, u.2⁻¹ * u.1), invFun := fun u => (u.1 * u.2, u.1),
      left_inv := fun ⟨a, b⟩ => by ext <;> simp,
      right_inv := fun ⟨b, c⟩ => by ext <;> simp }
  | ⟨2, _⟩, ⟨0, _⟩ =>
    { toFun := fun u => (u.2⁻¹ * u.1, u.1), invFun := fun u => (u.2, u.2 * u.1⁻¹),
      left_inv := fun ⟨a, b⟩ => by ext <;> simp,
      right_inv := fun ⟨c, a⟩ => by ext <;> simp }
  | ⟨2, _⟩, ⟨1, _⟩ =>
    { toFun := fun u => (u.2⁻¹ * u.1, u.2), invFun := fun u => (u.2 * u.1, u.2),
      left_inv := fun ⟨a, b⟩ => by ext <;> simp,
      right_inv := fun ⟨c, b⟩ => by ext <;> simp }
  | _, _ => Equiv.refl _

private lemma channelPairEquiv_apply {n : ℕ} (c₁ c₂ : Fin 3) (hc : c₁ ≠ c₂)
    (u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    channelPairEquiv c₁ c₂ hc u = (PermJoint.channel c₁ u, PermJoint.channel c₂ u) := by
  fin_cases c₁ <;> fin_cases c₂ <;> simp at hc ⊢ <;> rfl

private def channelSingleEquiv {n : ℕ} (c : Fin 3) :
    Equiv.Perm (Fin n) × Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) × Equiv.Perm (Fin n) :=
  match c with
  | ⟨0, _⟩ => Equiv.refl _
  | ⟨1, _⟩ =>
    { toFun := fun u => (u.2, u.1), invFun := fun u => (u.2, u.1),
      left_inv := fun ⟨_, _⟩ => rfl, right_inv := fun ⟨_, _⟩ => rfl }
  | ⟨2, _⟩ =>
    { toFun := fun u => (u.2⁻¹ * u.1, u.2), invFun := fun u => (u.2 * u.1, u.2),
      left_inv := fun ⟨a, b⟩ => by ext <;> simp,
      right_inv := fun ⟨c, b⟩ => by ext <;> simp }

private lemma channelSingleEquiv_fst {n : ℕ} (c : Fin 3)
    (u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    (channelSingleEquiv c u).1 = PermJoint.channel c u := by
  fin_cases c <;> rfl

private lemma weight_fits {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → PermTensor.Square n)
    (hA : ∀ c, PermTensor.Balanced (A c)) :
    PermSupport.Fits PermModel.feature (PermModel.rhs A) (PermJoint.weight A) := by
  let P : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hP0 : P ≠ 0 := (perm_card_pos n).ne'
  have hcard_prod : (Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℝ) = P * P := by
    simp [P, Fintype.card_prod]
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hbal : ∀ c, (∀ i, ∑ l, PermJoint.center A c i l = 0) ∧
      (∀ l, ∑ i, PermJoint.center A c i l = 0) := fun c => by
    simpa [PermJoint.center, PermTensor.center, one_div] using balanced_center_sums (by omega) (hA c)
  have hscore_sum : ∀ c, ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      PermEntries.score (PermJoint.center A c) (PermJoint.channel c u) = 0 := by
    intro c
    have heq : ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        PermEntries.score (PermJoint.center A c) (PermJoint.channel c u) =
        ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          PermEntries.score (PermJoint.center A c) u.1 := by
      refine Fintype.sum_equiv (channelSingleEquiv c) _ _ fun u => ?_
      rw [channelSingleEquiv_fst]
    rw [heq, Fintype.sum_prod_type]
    calc ∑ σ : Equiv.Perm (Fin n), ∑ _τ : Equiv.Perm (Fin n),
          PermEntries.score (PermJoint.center A c) σ
      _ = P * ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, PermJoint.center A c j (σ j) := by
        simp [P, PermEntries.score, Finset.sum_const, nsmul_eq_mul, Finset.mul_sum]
      _ = P * ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), PermJoint.center A c j (σ j) := by
        rw [Finset.sum_comm]
      _ = 0 := by
        have : ∀ j : Fin n, ∑ σ : Equiv.Perm (Fin n), PermJoint.center A c j (σ j) = 0 := by
          intro j
          rw [sum_perm_apply (by omega) j (PermJoint.center A c j), (hbal c).1 j, mul_zero]
        simp [this]
  constructor
  · simp only [PermJoint.weight, ← Finset.sum_div, PermJoint.density, Finset.sum_add_distrib,
      Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum]
    have hsum_c : ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        ∑ c : Fin 3, PermEntries.score (PermJoint.center A c) (PermJoint.channel c u) = 0 := by
      rw [Finset.sum_comm]
      exact Finset.sum_eq_zero fun c _ => hscore_sum c
    rw [hsum_c, mul_zero, add_zero, hcard_prod]
    field_simp [hP0]
  · rintro ⟨c, i, l⟩
    simp only [PermModel.rhs, PermJoint.weight, PermModel.feature, mul_ite, mul_one, mul_zero,
      hcard_prod]
    have h_one : ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        (if PermJoint.channel c u i = l then (1 : ℝ) else 0) = P * P / (n : ℝ) := by
      have heq : ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          (if PermJoint.channel c u i = l then (1 : ℝ) else 0) =
          ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            (if u.1 i = l then (1 : ℝ) else 0) := by
        refine Fintype.sum_equiv (channelSingleEquiv c) _ _ fun u => ?_
        rw [channelSingleEquiv_fst]
      rw [heq, Fintype.sum_prod_type]
      calc ∑ σ : Equiv.Perm (Fin n), ∑ _τ : Equiv.Perm (Fin n), (if σ i = l then (1 : ℝ) else 0)
        _ = ∑ σ : Equiv.Perm (Fin n), (if σ i = l then P else 0) := by
          refine Finset.sum_congr rfl fun σ _ => ?_
          split_ifs <;> simp [P]
        _ = P * ∑ σ : Equiv.Perm (Fin n), (if σ i = l then (1 : ℝ) else 0) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
        _ = P * ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l).card : ℝ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
        _ = P * (P / (n : ℝ)) := by rw [card_perm_apply_eq (by omega) i l]
        _ = P * P / (n : ℝ) := by ring
    have h_score : ∀ c' : Fin 3,
        ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          (if PermJoint.channel c u i = l then
            PermEntries.score (PermJoint.center A c') (PermJoint.channel c' u) else 0) =
          if c' = c then (P * P / ((n : ℝ) - 1)) * PermJoint.center A c i l else 0 := by
      intro c'
      by_cases hcc : c' = c
      · subst hcc
        simp only [↓reduceIte]
        have heq : ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            (if PermJoint.channel c' u i = l then
              PermEntries.score (PermJoint.center A c') (PermJoint.channel c' u) else 0) =
            ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
              (if u.1 i = l then PermEntries.score (PermJoint.center A c') u.1 else 0) := by
          refine Fintype.sum_equiv (channelSingleEquiv c') _ _ fun u => ?_
          rw [channelSingleEquiv_fst]
        rw [heq, Fintype.sum_prod_type]
        calc ∑ σ : Equiv.Perm (Fin n), ∑ _τ : Equiv.Perm (Fin n),
              (if σ i = l then PermEntries.score (PermJoint.center A c') σ else 0)
          _ = P * ∑ σ : Equiv.Perm (Fin n),
                (if σ i = l then ∑ j, PermJoint.center A c' j (σ j) else 0) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun σ _ => ?_
            simp [P, PermEntries.score, Finset.sum_const, nsmul_eq_mul]
          _ = P * ((P / ((n : ℝ) - 1)) * PermJoint.center A c' i l) := by
            rw [sum_perm_if_apply_score hn (PermJoint.center A c') (hbal c').1 (hbal c').2 i l]
          _ = (P * P / ((n : ℝ) - 1)) * PermJoint.center A c' i l := by ring
      · simp only [hcc, ↓reduceIte]
        have heq : ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            (if PermJoint.channel c u i = l then
              PermEntries.score (PermJoint.center A c') (PermJoint.channel c' u) else 0) =
            ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
              (if u.1 i = l then PermEntries.score (PermJoint.center A c') u.2 else 0) := by
          refine Fintype.sum_equiv (channelPairEquiv c c' (Ne.symm hcc)) _ _ fun u => ?_
          rw [channelPairEquiv_apply]
        rw [heq, Fintype.sum_prod_type]
        refine Finset.sum_eq_zero fun σ _ => ?_
        by_cases hσ : σ i = l
        · simp only [hσ, ↓reduceIte, PermEntries.score]
          calc ∑ τ : Equiv.Perm (Fin n), ∑ j : Fin n, PermJoint.center A c' j (τ j)
            _ = ∑ j : Fin n, ∑ τ : Equiv.Perm (Fin n), PermJoint.center A c' j (τ j) := Finset.sum_comm
            _ = 0 := by
              refine Finset.sum_eq_zero fun j _ => ?_
              rw [sum_perm_apply (by omega) j (PermJoint.center A c' j), (hbal c').1 j, mul_zero]
        · simp [hσ]
    have hsplit : ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        (if PermJoint.channel c u i = l then PermJoint.density A u else 0) =
        (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          if PermJoint.channel c u i = l then (1 : ℝ) else 0) +
        ((n : ℝ) - 1) * ∑ c' : Fin 3, ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          if PermJoint.channel c u i = l then
            PermEntries.score (PermJoint.center A c') (PermJoint.channel c' u) else 0 := by
      simp only [PermJoint.density]
      have ha : ∀ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          (if PermJoint.channel c u i = l then
            1 + ((n : ℝ) - 1) * ∑ c', PermEntries.score (PermJoint.center A c') (PermJoint.channel c' u)
           else 0) =
          (if PermJoint.channel c u i = l then (1 : ℝ) else 0) +
          ((n : ℝ) - 1) * ∑ c',
            (if PermJoint.channel c u i = l then
              PermEntries.score (PermJoint.center A c') (PermJoint.channel c' u) else 0) := by
        intro u
        split_ifs <;> simp
      simp_rw [ha, Finset.sum_add_distrib, ← Finset.mul_sum]
      congr 1
      rw [Finset.sum_comm]
    have hdiv : (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        if PermJoint.channel c u i = l then PermJoint.density A u / (P * P) else 0) =
        (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          if PermJoint.channel c u i = l then PermJoint.density A u else 0) / (P * P) := by
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [hdiv, hsplit, h_one]
    simp only [h_score, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    have hcent : PermJoint.center A c i l = A c i l - 1 / (n : ℝ) := rfl
    rw [hcent]
    field_simp [hP0, hn0, hn1]
    ring

private lemma weight_marginal_eq_canonical {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → PermTensor.Square n)
    (hA : ∀ c, PermTensor.Balanced (A c)) (i l j b : Fin n) :
    (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      if u.1 i = l ∧ u.2 j = b then PermJoint.weight A u else 0) =
      PermTensor.canonical (A 0) (A 1) (A 2) i l j b := by
  let P : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hP0 : P ≠ 0 := (perm_card_pos n).ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hcard_prod : (Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) : ℝ) = P * P := by
    simp [P, Fintype.card_prod]
  have hbal : ∀ c, (∀ r, ∑ s, PermJoint.center A c r s = 0) ∧
      (∀ s, ∑ r, PermJoint.center A c r s = 0) := fun c => by
    simpa [PermJoint.center, PermTensor.center, one_div] using balanced_center_sums (by omega) (hA c)
  have h_one : ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (if u.1 i = l ∧ u.2 j = b then (1 : ℝ) else 0) = (P / (n : ℝ)) * (P / (n : ℝ)) := by
    rw [Fintype.sum_prod_type]
    calc ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          (if σ i = l ∧ τ j = b then (1 : ℝ) else 0)
      _ = (∑ σ : Equiv.Perm (Fin n), if σ i = l then (1 : ℝ) else 0) *
          (∑ τ : Equiv.Perm (Fin n), if τ j = b then (1 : ℝ) else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp_all
      _ = ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l).card : ℝ) *
          ((Finset.univ.filter fun τ : Equiv.Perm (Fin n) => τ j = b).card : ℝ) := by
        simp [← Finset.sum_filter]
      _ = (P / (n : ℝ)) * (P / (n : ℝ)) := by
        rw [card_perm_apply_eq (by omega) i l, card_perm_apply_eq (by omega) j b]
  have h_s0 : ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (if u.1 i = l ∧ u.2 j = b then PermEntries.score (PermJoint.center A 0) u.1 else 0) =
      (P / ((n : ℝ) - 1) * PermJoint.center A 0 i l) * (P / (n : ℝ)) := by
    rw [Fintype.sum_prod_type]
    calc ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          (if σ i = l ∧ τ j = b then PermEntries.score (PermJoint.center A 0) σ else 0)
      _ = (∑ σ : Equiv.Perm (Fin n), if σ i = l then PermEntries.score (PermJoint.center A 0) σ else 0) *
          (∑ τ : Equiv.Perm (Fin n), if τ j = b then (1 : ℝ) else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp_all
      _ = (P / ((n : ℝ) - 1) * PermJoint.center A 0 i l) * (P / (n : ℝ)) := by
        simp only [PermEntries.score]
        rw [sum_perm_if_apply_score hn (PermJoint.center A 0) (hbal 0).1 (hbal 0).2 i l]
        congr 1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_perm_apply_eq (by omega) j b]
  have h_s1 : ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (if u.1 i = l ∧ u.2 j = b then PermEntries.score (PermJoint.center A 1) u.2 else 0) =
      (P / (n : ℝ)) * (P / ((n : ℝ) - 1) * PermJoint.center A 1 j b) := by
    rw [Fintype.sum_prod_type]
    calc ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
          (if σ i = l ∧ τ j = b then PermEntries.score (PermJoint.center A 1) τ else 0)
      _ = (∑ σ : Equiv.Perm (Fin n), if σ i = l then (1 : ℝ) else 0) *
          (∑ τ : Equiv.Perm (Fin n), if τ j = b then PermEntries.score (PermJoint.center A 1) τ else 0) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun σ _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp_all
      _ = (P / (n : ℝ)) * (P / ((n : ℝ) - 1) * PermJoint.center A 1 j b) := by
        simp only [PermEntries.score]
        rw [sum_perm_if_apply_score hn (PermJoint.center A 1) (hbal 1).1 (hbal 1).2 j b]
        congr 1
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_perm_apply_eq (by omega) i l]
  have h_pair_sum : ∀ x y : Fin n,
      (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        if u.1 i = l ∧ u.2 j = b ∧ u.1 x = u.2 y then (1 : ℝ) else 0) =
      if x = i ∧ y = j then (if l = b then (P / (n : ℝ)) * (P / (n : ℝ)) else 0)
      else if x = i ∧ y ≠ j then (if l ≠ b then (P / (n : ℝ)) * (P / ((n : ℝ) * ((n : ℝ) - 1))) else 0)
      else if x ≠ i ∧ y = j then (if l ≠ b then (P / ((n : ℝ) * ((n : ℝ) - 1))) * (P / (n : ℝ)) else 0)
      else ((if l = b then (n : ℝ) - 1 else (n : ℝ) - 2) *
        ((P / ((n : ℝ) * ((n : ℝ) - 1))) * (P / ((n : ℝ) * ((n : ℝ) - 1))))) := by
    intro x y
    rw [Fintype.sum_prod_type]
    have hsum_c : ∀ σ τ : Equiv.Perm (Fin n),
        (if σ i = l ∧ τ j = b ∧ σ x = τ y then (1 : ℝ) else 0) =
        ∑ c : Fin n, if σ i = l ∧ σ x = c ∧ τ j = b ∧ τ y = c then (1 : ℝ) else 0 := by
      intro σ τ
      rw [Finset.sum_eq_single (σ x)]
      · split_ifs <;> simp_all
      · intro c _ hc; split_ifs with h <;> simp_all [Ne.symm hc]
      · intro hnot; exfalso; exact hnot (Finset.mem_univ _)
    have hswap_c : (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        if σ i = l ∧ τ j = b ∧ σ x = τ y then (1 : ℝ) else 0) =
        ∑ c : Fin n,
          (∑ σ : Equiv.Perm (Fin n), if σ i = l ∧ σ x = c then (1 : ℝ) else 0) *
          (∑ τ : Equiv.Perm (Fin n), if τ j = b ∧ τ y = c then (1 : ℝ) else 0) := by
      calc ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
            if σ i = l ∧ τ j = b ∧ σ x = τ y then (1 : ℝ) else 0
        _ = ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ∑ c : Fin n,
              if σ i = l ∧ σ x = c ∧ τ j = b ∧ τ y = c then (1 : ℝ) else 0 := by
          refine Finset.sum_congr rfl fun σ _ => Finset.sum_congr rfl fun τ _ => hsum_c σ τ
        _ = ∑ c : Fin n, ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
              if σ i = l ∧ σ x = c ∧ τ j = b ∧ τ y = c then (1 : ℝ) else 0 := by
          have h1 : (∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n), ∑ c : Fin n,
              if σ i = l ∧ σ x = c ∧ τ j = b ∧ τ y = c then (1 : ℝ) else 0) =
              ∑ σ : Equiv.Perm (Fin n), ∑ c : Fin n, ∑ τ : Equiv.Perm (Fin n),
                if σ i = l ∧ σ x = c ∧ τ j = b ∧ τ y = c then (1 : ℝ) else 0 :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          rw [h1, Finset.sum_comm]
        _ = ∑ c : Fin n, _ := by
          refine Finset.sum_congr rfl fun c _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun σ _ => ?_
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun τ _ => by split_ifs <;> simp_all
    rw [hswap_c]
    by_cases hxi : x = i <;> by_cases hyj : y = j
    · subst hxi; subst hyj
      simp only [and_self, ↓reduceIte]
      have hc : ∀ c : Fin n,
          (∑ σ : Equiv.Perm (Fin n), if σ x = l ∧ σ x = c then (1 : ℝ) else 0) *
          (∑ τ : Equiv.Perm (Fin n), if τ y = b ∧ τ y = c then (1 : ℝ) else 0) =
          if c = l ∧ l = b then (P / (n : ℝ)) * (P / (n : ℝ)) else 0 := by
        intro c
        by_cases hcl : c = l <;> by_cases hlb : l = b
        · subst hcl; subst hlb
          simp only [and_self, ↓reduceIte]
          have h1 : (∑ σ : Equiv.Perm (Fin n), if σ x = c then (1 : ℝ) else 0) = P / (n : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
              card_perm_apply_eq (by omega) x c]
          have h2 : (∑ τ : Equiv.Perm (Fin n), if τ y = c then (1 : ℝ) else 0) = P / (n : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
              card_perm_apply_eq (by omega) y c]
          rw [h1, h2]
        · subst hcl; simp only [hlb, and_false, ↓reduceIte]
          have h0 : (∑ τ : Equiv.Perm (Fin n), if τ y = b ∧ τ y = c then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun τ _ => ?_
            split_ifs with h
            · exact False.elim (hlb (h.2.symm.trans h.1))
            · rfl
          rw [h0, mul_zero]
        · simp only [hcl, false_and, ↓reduceIte]
          have h0 : (∑ σ : Equiv.Perm (Fin n), if σ x = l ∧ σ x = c then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun σ _ => ?_
            split_ifs with h
            · exact False.elim (hcl (h.2.symm.trans h.1))
            · rfl
          rw [h0, zero_mul]
        · simp only [hcl, false_and, ↓reduceIte]
          have h0 : (∑ σ : Equiv.Perm (Fin n), if σ x = l ∧ σ x = c then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun σ _ => ?_
            split_ifs with h
            · exact False.elim (hcl (h.2.symm.trans h.1))
            · rfl
          rw [h0, zero_mul]
      simp_rw [hc]
      by_cases hlb : l = b
      · simp [hlb]
      · simp [hlb]
    · subst hxi
      have hnot1 : ¬(x = x ∧ y = j) := fun h => hyj h.2
      rw [if_neg hnot1, if_pos ⟨rfl, hyj⟩]
      have hc : ∀ c : Fin n,
          (∑ σ : Equiv.Perm (Fin n), if σ x = l ∧ σ x = c then (1 : ℝ) else 0) *
          (∑ τ : Equiv.Perm (Fin n), if τ j = b ∧ τ y = c then (1 : ℝ) else 0) =
          if c = l ∧ l ≠ b then (P / (n : ℝ)) * (P / ((n : ℝ) * ((n : ℝ) - 1))) else 0 := by
        intro c
        by_cases hcl : c = l <;> by_cases hlb : l ≠ b
        · subst hcl
          rw [if_pos ⟨rfl, hlb⟩]
          have h1 : (∑ σ : Equiv.Perm (Fin n), if σ x = c then (1 : ℝ) else 0) = P / (n : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
              card_perm_apply_eq (by omega) x c]
          have h2 : (∑ τ : Equiv.Perm (Fin n), if τ j = b ∧ τ y = c then (1 : ℝ) else 0) =
              P / ((n : ℝ) * ((n : ℝ) - 1)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
              card_perm_apply_two_eq hn (Ne.symm hyj) (Ne.symm hlb)]
          simp only [and_self]
          rw [h1, h2]
        · subst hcl
          have hbc : b = c := (not_ne_iff.mp hlb).symm
          simp only [hlb, and_false, ↓reduceIte]
          have h0 : (∑ τ : Equiv.Perm (Fin n), if τ j = b ∧ τ y = c then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun τ _ => ?_
            split_ifs with h
            · exact False.elim (hyj (τ.injective (h.2.trans (hbc ▸ h.1).symm)))
            · rfl
          rw [h0, mul_zero]
        · simp only [hcl, false_and, ↓reduceIte]
          have h0 : (∑ σ : Equiv.Perm (Fin n), if σ x = l ∧ σ x = c then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun σ _ => ?_
            split_ifs with h
            · exact False.elim (hcl (h.2.symm.trans h.1))
            · rfl
          rw [h0, zero_mul]
        · simp only [hcl, false_and, ↓reduceIte]
          have h0 : (∑ σ : Equiv.Perm (Fin n), if σ x = l ∧ σ x = c then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun σ _ => ?_
            split_ifs with h
            · exact False.elim (hcl (h.2.symm.trans h.1))
            · rfl
          rw [h0, zero_mul]
      simp_rw [hc]
      by_cases hlb : l ≠ b <;> simp [hlb]
    · subst hyj
      have hnot1 : ¬(x = i ∧ y = y) := fun h => hxi h.1
      have hnot2 : ¬(x = i ∧ y ≠ y) := fun h => hxi h.1
      rw [if_neg hnot1, if_neg hnot2, if_pos ⟨hxi, rfl⟩]
      have hc : ∀ c : Fin n,
          (∑ σ : Equiv.Perm (Fin n), if σ i = l ∧ σ x = c then (1 : ℝ) else 0) *
          (∑ τ : Equiv.Perm (Fin n), if τ y = b ∧ τ y = c then (1 : ℝ) else 0) =
          if c = b ∧ l ≠ b then (P / ((n : ℝ) * ((n : ℝ) - 1))) * (P / (n : ℝ)) else 0 := by
        intro c
        by_cases hcb : c = b <;> by_cases hlb : l ≠ b
        · subst hcb
          rw [if_pos ⟨rfl, hlb⟩]
          have h1 : (∑ σ : Equiv.Perm (Fin n), if σ i = l ∧ σ x = c then (1 : ℝ) else 0) =
              P / ((n : ℝ) * ((n : ℝ) - 1)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
              card_perm_apply_two_eq hn (Ne.symm hxi) hlb]
          have h2 : (∑ τ : Equiv.Perm (Fin n), if τ y = c then (1 : ℝ) else 0) = P / (n : ℝ) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
              card_perm_apply_eq (by omega) y c]
          simp only [and_self]
          rw [h1, h2]
        · subst hcb
          have hlc : l = c := not_ne_iff.mp hlb
          simp only [hlb, and_false, ↓reduceIte]
          have h0 : (∑ σ : Equiv.Perm (Fin n), if σ i = l ∧ σ x = c then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun σ _ => ?_
            split_ifs with h
            · exact False.elim (hxi (σ.injective (h.2.trans (hlc ▸ h.1).symm)))
            · rfl
          rw [h0, zero_mul]
        · simp only [hcb, false_and, ↓reduceIte]
          have h0 : (∑ τ : Equiv.Perm (Fin n), if τ y = b ∧ τ y = c then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun τ _ => ?_
            split_ifs with h
            · exact False.elim (hcb (h.2.symm.trans h.1))
            · rfl
          rw [h0, mul_zero]
        · simp only [hcb, false_and, ↓reduceIte]
          have h0 : (∑ τ : Equiv.Perm (Fin n), if τ y = b ∧ τ y = c then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun τ _ => ?_
            split_ifs with h
            · exact False.elim (hcb (h.2.symm.trans h.1))
            · rfl
          rw [h0, mul_zero]
      simp_rw [hc]
      by_cases hlb : l ≠ b <;> simp [hlb]
    · have hnot1 : ¬(x = i ∧ y = j) := fun h => hxi h.1
      have hnot2 : ¬(x = i ∧ y ≠ j) := fun h => hxi h.1
      have hnot3 : ¬(x ≠ i ∧ y = j) := fun h => hyj h.2
      rw [if_neg hnot1, if_neg hnot2, if_neg hnot3]
      have hc : ∀ c : Fin n,
          (∑ σ : Equiv.Perm (Fin n), if σ i = l ∧ σ x = c then (1 : ℝ) else 0) *
          (∑ τ : Equiv.Perm (Fin n), if τ j = b ∧ τ y = c then (1 : ℝ) else 0) =
          if c ≠ l ∧ c ≠ b then
            (P / ((n : ℝ) * ((n : ℝ) - 1))) * (P / ((n : ℝ) * ((n : ℝ) - 1))) else 0 := by
        intro c
        by_cases hcl : c ≠ l <;> by_cases hcb : c ≠ b
        · rw [if_pos ⟨hcl, hcb⟩]
          have h1 : (∑ σ : Equiv.Perm (Fin n), if σ i = l ∧ σ x = c then (1 : ℝ) else 0) =
              P / ((n : ℝ) * ((n : ℝ) - 1)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
              card_perm_apply_two_eq hn (Ne.symm hxi) hcl.symm]
          have h2 : (∑ τ : Equiv.Perm (Fin n), if τ j = b ∧ τ y = c then (1 : ℝ) else 0) =
              P / ((n : ℝ) * ((n : ℝ) - 1)) := by
            rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
              card_perm_apply_two_eq hn (Ne.symm hyj) hcb.symm]
          rw [h1, h2]
        · have heq : c = b := not_ne_iff.mp hcb
          subst heq
          simp only [ne_eq, not_true_eq_false, and_false, ↓reduceIte]
          have h0 : (∑ τ : Equiv.Perm (Fin n), if τ j = c ∧ τ y = c then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun τ _ => ?_
            split_ifs with h
            · exact False.elim (hyj (τ.injective (h.2.trans h.1.symm)))
            · rfl
          rw [h0, mul_zero]
        · have heq : c = l := not_ne_iff.mp hcl
          subst heq
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          have h0 : (∑ σ : Equiv.Perm (Fin n), if σ i = c ∧ σ x = c then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun σ _ => ?_
            split_ifs with h
            · exact False.elim (hxi (σ.injective (h.2.trans h.1.symm)))
            · rfl
          rw [h0, zero_mul]
        · have heq : c = l := not_ne_iff.mp hcl
          subst heq
          simp only [ne_eq, not_true_eq_false, false_and, ↓reduceIte]
          have h0 : (∑ σ : Equiv.Perm (Fin n), if σ i = c ∧ σ x = c then (1 : ℝ) else 0) = 0 := by
            refine Finset.sum_eq_zero fun σ _ => ?_
            split_ifs with h
            · exact False.elim (hxi (σ.injective (h.2.trans h.1.symm)))
            · rfl
          rw [h0, zero_mul]
      simp_rw [hc, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      congr 1
      by_cases hlb : l = b
      · subst hlb
        have hflt : (Finset.univ.filter fun c : Fin n => c ≠ l ∧ c ≠ l) = Finset.univ.erase l := by
          ext c; simp [Finset.mem_erase]
        rw [hflt, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp [Nat.cast_sub (by omega : 1 ≤ n)]
      · have hflt : (Finset.univ.filter fun c : Fin n => c ≠ l ∧ c ≠ b) =
            (Finset.univ.erase l).erase b := by
          ext c; simp [Finset.mem_erase, and_comm]
        rw [hflt, Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨Ne.symm hlb, Finset.mem_univ _⟩),
          Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
        simp only [hlb, ↓reduceIte]
        rw [Nat.cast_sub (by omega : 1 ≤ n - 1), Nat.cast_sub (by omega : 1 ≤ n)]
        simp only [Nat.cast_one]
        ring
  have h_s2 : ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      (if u.1 i = l ∧ u.2 j = b then PermEntries.score (PermJoint.center A 2) (u.2⁻¹ * u.1) else 0) =
      (P * P / (((n : ℝ) - 1) * ((n : ℝ) - 1))) *
        PermTensor.kernel l b * PermJoint.center A 2 i j := by
    let M := PermJoint.center A 2
    have hscore_eq : ∀ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        (if u.1 i = l ∧ u.2 j = b then PermEntries.score (PermJoint.center A 2) (u.2⁻¹ * u.1) else 0) =
        ∑ x : Fin n, ∑ y : Fin n,
          if u.1 i = l ∧ u.2 j = b ∧ u.1 x = u.2 y then M x y else 0 := by
      intro u
      by_cases hu : u.1 i = l ∧ u.2 j = b
      · simp only [hu, true_and, ↓reduceIte, PermEntries.score]
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_eq_single ((u.2⁻¹ * u.1) x)]
        · have heq : u.1 x = u.2 ((u.2⁻¹ * u.1) x) := by simp [Equiv.Perm.mul_apply]
          simp only [heq, ↓reduceIte]
          rfl
        · intro y _ hy
          have hne : u.1 x ≠ u.2 y := by
            intro h
            apply hy
            simp only [Equiv.Perm.mul_apply]
            exact u.2.eq_symm_apply.mpr h.symm
          simp [hne]
        · intro hnot; exfalso; exact hnot (Finset.mem_univ _)
      · simp only [← and_assoc, hu, false_and, ↓reduceIte, Finset.sum_const_zero]
    have hscore_rw : (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        if u.1 i = l ∧ u.2 j = b then PermEntries.score (PermJoint.center A 2) (u.2⁻¹ * u.1) else 0) =
        ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), ∑ x : Fin n, ∑ y : Fin n,
          if u.1 i = l ∧ u.2 j = b ∧ u.1 x = u.2 y then M x y else 0 :=
      Finset.sum_congr rfl fun u _ => hscore_eq u
    rw [hscore_rw]
    rw [Finset.sum_comm]
    have hswap2 : ∑ x : Fin n, ∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n), ∑ y : Fin n,
        (if u.1 i = l ∧ u.2 j = b ∧ u.1 x = u.2 y then M x y else 0) =
        ∑ x : Fin n, ∑ y : Fin n,
          (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            if u.1 i = l ∧ u.2 j = b ∧ u.1 x = u.2 y then (1 : ℝ) else 0) * M x y := by
      refine Finset.sum_congr rfl fun x _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun y _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> ring
    rw [hswap2]
    let c00 : ℝ := if l = b then (P / (n : ℝ)) * (P / (n : ℝ)) else 0
    let c01 : ℝ := if l ≠ b then (P / (n : ℝ)) * (P / ((n : ℝ) * ((n : ℝ) - 1))) else 0
    let c10 : ℝ := if l ≠ b then (P / ((n : ℝ) * ((n : ℝ) - 1))) * (P / (n : ℝ)) else 0
    let c11 : ℝ := (if l = b then (n : ℝ) - 1 else (n : ℝ) - 2) *
        ((P / ((n : ℝ) * ((n : ℝ) - 1))) * (P / ((n : ℝ) * ((n : ℝ) - 1))))
    have hterm_xy : ∀ x y : Fin n,
        (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          if u.1 i = l ∧ u.2 j = b ∧ u.1 x = u.2 y then (1 : ℝ) else 0) * M x y =
        (if x = i ∧ y = j then c00 * M x y
         else if x = i ∧ y ≠ j then c01 * M x y
         else if x ≠ i ∧ y = j then c10 * M x y
         else c11 * M x y) := by
      intro x y
      rw [h_pair_sum x y]
      simp only [c00, c01, c10, c11]
      split_ifs <;> rfl
    simp_rw [hterm_xy]
    have hsplit_sum : ∑ x : Fin n, ∑ y : Fin n,
        (if x = i ∧ y = j then c00 * M x y
         else if x = i ∧ y ≠ j then c01 * M x y
         else if x ≠ i ∧ y = j then c10 * M x y
         else c11 * M x y) =
        c00 * M i j + c01 * (∑ y : Fin n, if y ≠ j then M i y else 0) +
        c10 * (∑ x : Fin n, if x ≠ i then M x j else 0) +
        c11 * (∑ x : Fin n, ∑ y : Fin n, if x ≠ i ∧ y ≠ j then M x y else 0) := by
      have hi_split : ∀ f : Fin n → ℝ, ∑ x : Fin n, f x = f i + ∑ x : Fin n, if x ≠ i then f x else 0 := by
        intro f
        have hs := Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)
        rw [← hs]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp [Finset.mem_erase]
      have hj_split : ∀ f : Fin n → ℝ, ∑ y : Fin n, f y = f j + ∑ y : Fin n, if y ≠ j then f y else 0 := by
        intro f
        have hs := Finset.add_sum_erase Finset.univ f (Finset.mem_univ j)
        rw [← hs]
        congr 1
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y; simp [Finset.mem_erase]
      rw [hi_split]
      have ha : (∑ y : Fin n,
          (if i = i ∧ y = j then c00 * M i y
           else if i = i ∧ y ≠ j then c01 * M i y
           else if i ≠ i ∧ y = j then c10 * M i y
           else c11 * M i y)) =
          c00 * M i j + c01 * ∑ y : Fin n, if y ≠ j then M i y else 0 := by
        rw [hj_split]
        simp only [true_and, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => by by_cases hy : y = j <;> simp [hy]
      have hb : (∑ x : Fin n, if x ≠ i then ∑ y : Fin n,
          (if x = i ∧ y = j then c00 * M x y
           else if x = i ∧ y ≠ j then c01 * M x y
           else if x ≠ i ∧ y = j then c10 * M x y
           else c11 * M x y) else 0) =
          c10 * (∑ x : Fin n, if x ≠ i then M x j else 0) +
          c11 * (∑ x : Fin n, ∑ y : Fin n, if x ≠ i ∧ y ≠ j then M x y else 0) := by
        have hinner : ∀ x : Fin n,
            (if x ≠ i then ∑ y : Fin n,
              (if x = i ∧ y = j then c00 * M x y
               else if x = i ∧ y ≠ j then c01 * M x y
               else if x ≠ i ∧ y = j then c10 * M x y
               else c11 * M x y) else 0) =
            (if x ≠ i then c10 * M x j else 0) +
            (if x ≠ i then c11 * ∑ y : Fin n, if y ≠ j then M x y else 0 else 0) := by
          intro x
          by_cases hx : x = i
          · simp [hx]
          · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte]
            rw [hj_split]
            simp only [hx, false_and, true_and, ne_eq, not_true_eq_false, ↓reduceIte]
            congr 1
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun y _ => by by_cases hy : y = j <;> simp [hy]
        simp_rw [hinner, Finset.sum_add_distrib]
        congr 1
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
        · rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun x _ => by
            by_cases hx : x = i
            · simp [hx]
            · simp only [hx, ne_eq, not_false_eq_true, ↓reduceIte, true_and]
      rw [ha, hb]
      ring
    rw [hsplit_sum]
    have hm_row : (∑ y : Fin n, if y ≠ j then M i y else 0) = -M i j := by
      have hs := Finset.add_sum_erase Finset.univ (fun y => M i y) (Finset.mem_univ j)
      have h0 : ∑ y : Fin n, M i y = 0 := (hbal 2).1 i
      rw [h0] at hs
      have heq : (∑ y : Fin n, if y ≠ j then M i y else 0) = ∑ y ∈ Finset.univ.erase j, M i y := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext y; simp [Finset.mem_erase]
      rw [heq]
      linarith
    have hm_col : (∑ x : Fin n, if x ≠ i then M x j else 0) = -M i j := by
      have hs := Finset.add_sum_erase Finset.univ (fun x => M x j) (Finset.mem_univ i)
      have h0 : ∑ x : Fin n, M x j = 0 := (hbal 2).2 j
      rw [h0] at hs
      have heq : (∑ x : Fin n, if x ≠ i then M x j else 0) = ∑ x ∈ Finset.univ.erase i, M x j := by
        rw [← Finset.sum_filter]
        refine Finset.sum_congr ?_ (fun _ _ => rfl)
        ext x; simp [Finset.mem_erase]
      rw [heq]
      linarith
    have hm_both : (∑ x : Fin n, ∑ y : Fin n, if x ≠ i ∧ y ≠ j then M x y else 0) = M i j := by
      have hrow_x : ∀ x : Fin n, (∑ y : Fin n, if x ≠ i ∧ y ≠ j then M x y else 0) =
          if x ≠ i then -M x j else 0 := by
        intro x
        by_cases hx : x = i
        · simp [hx]
        · simp only [hx, ne_eq, not_false_eq_true, true_and, ↓reduceIte]
          have hs := Finset.add_sum_erase Finset.univ (fun y => M x y) (Finset.mem_univ j)
          have h0 : ∑ y : Fin n, M x y = 0 := (hbal 2).1 x
          rw [h0] at hs
          have heq : (∑ y : Fin n, if y ≠ j then M x y else 0) = ∑ y ∈ Finset.univ.erase j, M x y := by
            rw [← Finset.sum_filter]
            refine Finset.sum_congr ?_ (fun _ _ => rfl)
            ext y; simp [Finset.mem_erase]
          rw [heq]
          linarith
      simp_rw [hrow_x]
      have hneg : (∑ x : Fin n, if x ≠ i then -M x j else 0) =
          -(∑ x : Fin n, if x ≠ i then M x j else 0) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> simp
      rw [hneg, hm_col, neg_neg]
    rw [hm_row, hm_col, hm_both]
    by_cases hlb : l = b
    · simp only [c00, c01, c10, c11, hlb, ↓reduceIte, ne_eq, not_true_eq_false, PermTensor.kernel]
      field_simp [hn0, hn1]
      ring
    · simp only [c00, c01, c10, c11, hlb, ↓reduceIte, ne_eq, not_false_eq_true, PermTensor.kernel]
      field_simp [hn0, hn1]
      ring
  have hsplit_w : (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
      if u.1 i = l ∧ u.2 j = b then PermJoint.weight A u else 0) =
      ((∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          if u.1 i = l ∧ u.2 j = b then (1 : ℝ) else 0) +
       ((n : ℝ) - 1) * (
         (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            if u.1 i = l ∧ u.2 j = b then PermEntries.score (PermJoint.center A 0) u.1 else 0) +
         (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            if u.1 i = l ∧ u.2 j = b then PermEntries.score (PermJoint.center A 1) u.2 else 0) +
         (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
            if u.1 i = l ∧ u.2 j = b then PermEntries.score (PermJoint.center A 2) (u.2⁻¹ * u.1) else 0))) /
       (P * P) := by
    have hdiv : (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        if u.1 i = l ∧ u.2 j = b then PermJoint.weight A u else 0) =
        (∑ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
          if u.1 i = l ∧ u.2 j = b then PermJoint.density A u else 0) / (P * P) := by
      simp only [PermJoint.weight, hcard_prod]
      rw [Finset.sum_div]
      refine Finset.sum_congr rfl fun u _ => by split_ifs <;> simp
    rw [hdiv]
    congr 1
    have hpt : ∀ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        (if u.1 i = l ∧ u.2 j = b then PermJoint.density A u else 0) =
        (if u.1 i = l ∧ u.2 j = b then (1 : ℝ) else 0) +
        ((n : ℝ) - 1) * (
          (if u.1 i = l ∧ u.2 j = b then PermEntries.score (PermJoint.center A 0) u.1 else 0) +
          (if u.1 i = l ∧ u.2 j = b then PermEntries.score (PermJoint.center A 1) u.2 else 0) +
          (if u.1 i = l ∧ u.2 j = b then PermEntries.score (PermJoint.center A 2) (u.2⁻¹ * u.1) else 0)) := by
      intro u
      by_cases hu : u.1 i = l ∧ u.2 j = b
      · rw [if_pos hu, if_pos hu, if_pos hu, if_pos hu, if_pos hu]
        simp only [PermJoint.density, PermJoint.channel, Fin.sum_univ_three,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        rfl
      · simp [hu]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_add_distrib]
  rw [hsplit_w, h_one, h_s0, h_s1, h_s2]
  simp only [PermTensor.canonical, PermTensor.center, PermJoint.center, one_div]
  field_simp [hP0, hn0, hn1]
  ring

private lemma weight_l2_min {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → PermTensor.Square n)
    (hA : ∀ c, PermTensor.Balanced (A c))
    {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ}
    (hp : PermSupport.Fits PermModel.feature (PermModel.rhs A) p) :
    (∑ u, PermJoint.weight A u ^ 2) ≤ ∑ u, p u ^ 2 ∧
      ((∑ u, PermJoint.weight A u ^ 2) = ∑ u, p u ^ 2 ↔ p = PermJoint.weight A) := by
  have hw := weight_fits hn A hA
  let d : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) → ℝ := fun u => p u - PermJoint.weight A u
  have hd_sum : ∑ u, d u = 0 := by
    simp only [d, Finset.sum_sub_distrib, hp.1, hw.1, sub_self]
  have hd_feat : ∀ s : PermModel.Ind n, ∑ u, PermModel.feature u s * d u = 0 := by
    intro s
    have h1 := hp.2 s
    have h2 := hw.2 s
    calc ∑ u, PermModel.feature u s * (p u - PermJoint.weight A u)
      _ = ∑ u, p u * PermModel.feature u s - ∑ u, PermJoint.weight A u * PermModel.feature u s := by
        simp_rw [mul_sub, Finset.sum_sub_distrib, mul_comm (PermModel.feature _ s)]
      _ = PermModel.rhs A s - PermModel.rhs A s := by rw [h1, h2]
      _ = 0 := sub_self _
  have horth : ∑ u, PermJoint.weight A u * d u = 0 := by
    let P : ℝ := Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
    have hsum_feat : ∀ u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n),
        (∑ c : Fin 3, ∑ j : Fin n, PermJoint.center A c j (PermJoint.channel c u j)) =
        ∑ c : Fin 3, ∑ j : Fin n, ∑ l : Fin n,
          PermJoint.center A c j l * PermModel.feature u (c, j, l) := by
      intro u
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single (PermJoint.channel c u j)]
      · simp [PermModel.feature]
      · intro l _ hl
        simp [PermModel.feature, Ne.symm hl]
      · intro hnot; exfalso; exact hnot (Finset.mem_univ _)
    have hrepr : ∀ u, PermJoint.weight A u =
        (1 / P) + (1 / P) * (((n : ℝ) - 1) * ∑ c : Fin 3, ∑ j : Fin n, ∑ l : Fin n,
          PermJoint.center A c j l * PermModel.feature u (c, j, l)) := by
      intro u
      simp only [PermJoint.weight, PermJoint.density, PermEntries.score, P]
      rw [hsum_feat u]
      ring
    simp_rw [hrepr, add_mul, Finset.sum_add_distrib, ← Finset.mul_sum, hd_sum, mul_zero, zero_add]
    have hzero : ∑ u, ∑ c : Fin 3, ∑ j : Fin n, ∑ l : Fin n,
        PermJoint.center A c j l * (PermModel.feature u (c, j, l) * d u) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun c _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun l _ => ?_
      rw [← Finset.mul_sum, hd_feat (c, j, l), mul_zero]
    have hrearr : ∑ u, (1 / P) * (((n : ℝ) - 1) * ∑ c : Fin 3, ∑ j : Fin n, ∑ l : Fin n,
        PermJoint.center A c j l * PermModel.feature u (c, j, l)) * d u =
        (1 / P) * (((n : ℝ) - 1) * ∑ u, ∑ c : Fin 3, ∑ j : Fin n, ∑ l : Fin n,
          PermJoint.center A c j l * (PermModel.feature u (c, j, l) * d u)) := by
      calc ∑ u, (1 / P) * (((n : ℝ) - 1) * ∑ c : Fin 3, ∑ j : Fin n, ∑ l : Fin n,
              PermJoint.center A c j l * PermModel.feature u (c, j, l)) * d u
        _ = ∑ u, (1 / P) * (((n : ℝ) - 1) * ((∑ c : Fin 3, ∑ j : Fin n, ∑ l : Fin n,
              PermJoint.center A c j l * PermModel.feature u (c, j, l)) * d u)) := by
          refine Finset.sum_congr rfl fun u _ => by ring
        _ = (1 / P) * (((n : ℝ) - 1) * ∑ u, ((∑ c : Fin 3, ∑ j : Fin n, ∑ l : Fin n,
              PermJoint.center A c j l * PermModel.feature u (c, j, l)) * d u)) := by
          rw [← Finset.mul_sum, ← Finset.mul_sum]
        _ = (1 / P) * (((n : ℝ) - 1) * ∑ u, ∑ c : Fin 3, ∑ j : Fin n, ∑ l : Fin n,
              PermJoint.center A c j l * (PermModel.feature u (c, j, l) * d u)) := by
          congr 2
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun c _ => by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by
              rw [Finset.sum_mul]
              refine Finset.sum_congr rfl fun l _ => by ring
    rw [hrearr, hzero, mul_zero, mul_zero]
  have hpyth : ∑ u, p u ^ 2 = ∑ u, PermJoint.weight A u ^ 2 + ∑ u, d u ^ 2 := by
    have hpt : ∀ u, p u ^ 2 = PermJoint.weight A u ^ 2 + 2 * (PermJoint.weight A u * d u) + d u ^ 2 := by
      intro u
      have : p u = PermJoint.weight A u + d u := by simp [d]
      rw [this]; ring
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum, horth, mul_zero, add_zero]
  have hd_nn : 0 ≤ ∑ u, d u ^ 2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  constructor
  · linarith
  · constructor
    · intro heq
      have hd0 : ∑ u, d u ^ 2 = 0 := by linarith
      have hpt0 := (Finset.sum_eq_zero_iff_of_nonneg fun _ _ => sq_nonneg _).mp hd0
      ext u
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp (hpt0 u (Finset.mem_univ _)))
    · intro hpw
      rw [hpw]

private lemma weight_pos_of_lower_bound {n : ℕ} (hn : 2 ≤ n) (A : Fin 3 → PermTensor.Square n)
    (ε : ℝ) (hε : ((n : ℝ) - 1) * 3 * (n : ℝ) * ε < 1)
    (hbound : ∀ c i l, -ε ≤ PermJoint.center A c i l)
    (u : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :
    0 < PermJoint.weight A u := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsum : -(3 * (n : ℝ) * ε) ≤
      ∑ c : Fin 3, PermEntries.score (PermJoint.center A c) (PermJoint.channel c u) := by
    calc -(3 * (n : ℝ) * ε)
      _ = ∑ _c : Fin 3, ∑ _j : Fin n, (-ε) := by
        simp [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
      _ ≤ ∑ c : Fin 3, ∑ j : Fin n, PermJoint.center A c j (PermJoint.channel c u j) :=
        Finset.sum_le_sum fun c _ => Finset.sum_le_sum fun j _ => hbound c j _
  have hdens : 0 < PermJoint.density A u := by
    have hmul := mul_le_mul_of_nonneg_left hsum hn1
    have : 1 + ((n : ℝ) - 1) * (-(3 * (n : ℝ) * ε)) ≤ PermJoint.density A u := by
      simpa [PermJoint.density] using add_le_add_right hmul 1
    linarith
  have hcard : (0 : ℝ) < Fintype.card (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos (α := Equiv.Perm (Fin n) × Equiv.Perm (Fin n))
  exact div_pos hdens hcard

private lemma thin_props {n : ℕ} (hn : 2 ≤ n) (ε : ℝ) :
    PermTensor.Balanced (PermModel.thin n ε) ∧
    PermJoint.density (fun _ => PermModel.thin n ε) ((1, 1) : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) =
      1 - ((n : ℝ) - 1) * 3 * (n : ℝ) * ε := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro i
    simp only [PermModel.thin, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    field_simp [hn0, hn1]
    ring
  · intro l
    simp only [PermModel.thin, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte]
    field_simp [hn0, hn1]
    ring
  · have hch : ∀ c : Fin 3, PermJoint.channel c ((1, 1) : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) = 1 := by
      intro c; fin_cases c <;> simp [PermJoint.channel]
    have hterm : ∀ j : Fin n, PermModel.thin n ε j j - 1 / (n : ℝ) = -ε := by
      intro j; simp [PermModel.thin]
    simp only [PermJoint.density, hch, PermEntries.score, PermJoint.center, Equiv.Perm.one_apply]
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring

end Part1

section Part2

private lemma support_lp_prop {Ω J : Type*} [Fintype Ω] (D : Ω → J → ℝ) (b : J → ℝ)
    (hp0 : ∃ p, PermSupport.Law D b p) :
    (∃ x z t, PermSupport.Lift D b x z t ∧
      (∀ w, (z w = 1 ↔ PermSupport.viable D b w) ∧ (z w = 0 ↔ ¬ PermSupport.viable D b w)) ∧
      ∀ x' z' t', PermSupport.Lift D b x' z' t' → ∀ w, z' w ≤ z w) ∧
    (∀ x z t, PermSupport.Lift D b x z t →
      (∀ x' z' t', PermSupport.Lift D b x' z' t' → (∑ w, z' w) ≤ ∑ w, z w) →
      PermSupport.Law D b (fun w => x w / t) ∧
        ∀ w, (0 < x w / t ↔ PermSupport.viable D b w) ∧ (z w = 1 ↔ PermSupport.viable D b w)) := by
  classical
  let V : Finset Ω := Finset.univ.filter (fun w => PermSupport.viable D b w)
  have hV_ne : V.Nonempty := by
    obtain ⟨p₀, hp₀_nn, hp₀_sum, _⟩ := hp0
    by_contra hemp
    rw [Finset.not_nonempty_iff_eq_empty] at hemp
    have hp₀_zero : ∀ w, p₀ w = 0 := by
      intro w
      by_contra hne
      have hpos : 0 < p₀ w := lt_of_le_of_ne (hp₀_nn w) (Ne.symm hne)
      have hmem : w ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨p₀, ⟨hp₀_nn, hp₀_sum, by assumption⟩, hpos⟩⟩
      rw [hemp] at hmem
      exact Finset.notMem_empty _ hmem
    have hsum0 : ∑ w, p₀ w = 0 := Finset.sum_eq_zero fun w _ => hp₀_zero w
    linarith
  let pw : Ω → Ω → ℝ := fun w =>
    if hw : PermSupport.viable D b w then hw.choose else fun _ => 0
  have hpw_law : ∀ w ∈ V, PermSupport.Law D b (pw w) := by
    intro w hw
    have hv : PermSupport.viable D b w := (Finset.mem_filter.mp hw).2
    simpa only [pw, dif_pos hv] using hv.choose_spec.1
  have hpw_pos : ∀ w ∈ V, 0 < pw w w := by
    intro w hw
    have hv : PermSupport.viable D b w := (Finset.mem_filter.mp hw).2
    simpa only [pw, dif_pos hv] using hv.choose_spec.2
  have hV_card_pos : (0 : ℝ) < V.card := Nat.cast_pos.mpr hV_ne.card_pos
  let p_avg : Ω → ℝ := fun u => (∑ w ∈ V, pw w u) / (V.card : ℝ)
  have hp_avg_law : PermSupport.Law D b p_avg := by
    refine ⟨?_, ?_, ?_⟩
    · intro u
      exact div_nonneg (Finset.sum_nonneg fun w hw => (hpw_law w hw).1 u) hV_card_pos.le
    · calc ∑ u, p_avg u
        _ = (∑ u, ∑ w ∈ V, pw w u) / (V.card : ℝ) := by simp [p_avg, ← Finset.sum_div]
        _ = (∑ w ∈ V, ∑ u, pw w u) / (V.card : ℝ) := by rw [Finset.sum_comm]
        _ = (∑ _w ∈ V, (1 : ℝ)) / (V.card : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl fun w hw => (hpw_law w hw).2.1
        _ = 1 := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact div_self hV_card_pos.ne'
    · intro j
      calc ∑ u, p_avg u * D u j
        _ = (∑ u, ∑ w ∈ V, pw w u * D u j) / (V.card : ℝ) := by
          simp only [p_avg, div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
        _ = (∑ w ∈ V, ∑ u, pw w u * D u j) / (V.card : ℝ) := by rw [Finset.sum_comm]
        _ = (∑ _w ∈ V, b j) / (V.card : ℝ) := by
          congr 1
          exact Finset.sum_congr rfl fun w hw => (hpw_law w hw).2.2 j
        _ = b j := by
          simp only [Finset.sum_const, nsmul_eq_mul]
          field_simp [hV_card_pos.ne']
  have hp_avg_pos : ∀ u ∈ V, 0 < p_avg u := by
    intro u hu
    refine div_pos ?_ hV_card_pos
    have hle : pw u u ≤ ∑ w ∈ V, pw w u :=
      Finset.single_le_sum (fun w hw => (hpw_law w hw).1 u) hu
    exact lt_of_lt_of_le (hpw_pos u hu) hle
  let m : ℝ := V.inf' hV_ne p_avg
  have hm_pos : 0 < m := (Finset.lt_inf'_iff hV_ne).mpr hp_avg_pos
  let t₀ : ℝ := max 1 (1 / m)
  have ht₀_ge1 : 1 ≤ t₀ := le_max_left _ _
  have ht₀_inv : 1 / m ≤ t₀ := le_max_right _ _
  have ht₀_pos : 0 < t₀ := lt_of_lt_of_le zero_lt_one ht₀_ge1
  let x₀ : Ω → ℝ := fun u => t₀ * p_avg u
  let z₀ : Ω → ℝ := fun u => if PermSupport.viable D b u then 1 else 0
  have hLift₀ : PermSupport.Lift D b x₀ z₀ t₀ := by
    refine ⟨ht₀_ge1, ?_, ?_, ?_⟩
    · calc ∑ u, x₀ u = t₀ * ∑ u, p_avg u := by simp [x₀, ← Finset.mul_sum]
        _ = t₀ := by rw [hp_avg_law.2.1, mul_one]
    · intro j
      calc ∑ u, x₀ u * D u j = t₀ * ∑ u, p_avg u * D u j := by
            simp [x₀, mul_assoc, ← Finset.mul_sum]
        _ = t₀ * b j := by rw [hp_avg_law.2.2 j]
    · intro u
      by_cases hu : PermSupport.viable D b u
      · have hmem : u ∈ V := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu⟩
        have hm_le : m ≤ p_avg u := Finset.inf'_le p_avg hmem
        have hmul : (1 / m) * m ≤ t₀ * p_avg u :=
          mul_le_mul ht₀_inv hm_le hm_pos.le ht₀_pos.le
        have hone : (1 / m) * m = 1 := one_div_mul_cancel hm_pos.ne'
        simp only [z₀, if_pos hu, x₀]
        refine ⟨zero_le_one, le_rfl, ?_⟩
        linarith
      · simp only [z₀, if_neg hu, x₀]
        exact ⟨le_rfl, zero_le_one, mul_nonneg ht₀_pos.le (hp_avg_law.1 u)⟩
  have hlaw_of_lift : ∀ x' z' t', PermSupport.Lift D b x' z' t' →
      PermSupport.Law D b (fun w => x' w / t') := by
    intro x' z' t' ⟨ht'1, hx'sum, hx'D, hzx'⟩
    have ht'pos : 0 < t' := lt_of_lt_of_le zero_lt_one ht'1
    refine ⟨fun w => div_nonneg (le_trans (hzx' w).1 (hzx' w).2.2) ht'pos.le, ?_, ?_⟩
    · rw [← Finset.sum_div, hx'sum, div_self ht'pos.ne']
    · intro j
      calc ∑ w, (x' w / t') * D w j = (∑ w, x' w * D w j) / t' := by
            simp [div_mul_eq_mul_div, ← Finset.sum_div]
        _ = (t' * b j) / t' := by rw [hx'D j]
        _ = b j := by field_simp [ht'pos.ne']
  have hz_le_z₀ : ∀ x' z' t', PermSupport.Lift D b x' z' t' → ∀ w, z' w ≤ z₀ w := by
    intro x' z' t' hL w
    have hlaw' := hlaw_of_lift x' z' t' hL
    have ht'pos : 0 < t' := lt_of_lt_of_le zero_lt_one hL.1
    by_cases hw : PermSupport.viable D b w
    · simp only [z₀, if_pos hw]
      exact (hL.2.2.2 w).2.1
    · simp only [z₀, if_neg hw]
      have hx'0 : x' w / t' ≤ 0 := by
        by_contra hpos
        push Not at hpos
        exact hw ⟨fun u => x' u / t', hlaw', hpos⟩
      have hx'le : x' w ≤ 0 := by
        have := mul_nonpos_of_nonpos_of_nonneg hx'0 ht'pos.le
        rwa [div_mul_cancel₀ _ ht'pos.ne'] at this
      exact le_trans (hL.2.2.2 w).2.2 hx'le
  constructor
  · refine ⟨x₀, z₀, t₀, hLift₀, ?_, hz_le_z₀⟩
    intro w
    by_cases hw : PermSupport.viable D b w
    · simp [z₀, hw]
    · simp [z₀, hw]
  · intro x z t hL hmax
    have hlaw := hlaw_of_lift x z t hL
    have hle_pt : ∀ w, z w ≤ z₀ w := hz_le_z₀ x z t hL
    have hsum_le : ∑ w, z₀ w ≤ ∑ w, z w := hmax x₀ z₀ t₀ hLift₀
    have hz_eq : ∀ w, z w = z₀ w := by
      have hdiff0 : ∑ w, (z₀ w - z w) = 0 := by
        simp only [Finset.sum_sub_distrib]
        have hsum_ge : ∑ w, z w ≤ ∑ w, z₀ w := Finset.sum_le_sum fun w _ => hle_pt w
        linarith
      have hdiff_nn := (Finset.sum_eq_zero_iff_of_nonneg fun w _ => sub_nonneg.mpr (hle_pt w)).mp hdiff0
      intro w
      exact (sub_eq_zero.mp (hdiff_nn w (Finset.mem_univ _))).symm
    refine ⟨hlaw, fun w => ⟨?_, ?_⟩⟩
    · constructor
      · intro hpos
        exact ⟨fun u => x u / t, hlaw, hpos⟩
      · intro hv
        have hzw : z w = 1 := by simp [hz_eq w, z₀, hv]
        have hxge : 1 ≤ x w := by linarith [(hL.2.2.2 w).2.2]
        have htpos : 0 < t := lt_of_lt_of_le zero_lt_one hL.1
        exact div_pos (lt_of_lt_of_le zero_lt_one hxge) htpos
    · simp [hz_eq w, z₀]

end Part2

section Part3

private def singleEdgeEquiv {v n : ℕ} (e : PermNetwork.Edge v) :
    (Fin v → Equiv.Perm (Fin n)) ≃
      Equiv.Perm (Fin n) × ({k : Fin v // k ≠ e.1.1} → Equiv.Perm (Fin n)) where
  toFun g := ((g e.1.2)⁻¹ * g e.1.1, fun k => g k.1)
  invFun p k :=
    if hk : k = e.1.1 then p.2 ⟨e.1.2, ne_of_gt e.2⟩ * p.1
    else p.2 ⟨k, hk⟩
  left_inv g := by
    ext k x
    by_cases hk : k = e.1.1
    · simp [hk, Equiv.Perm.mul_apply]
    · simp [hk]
  right_inv p := by
    apply Prod.ext
    · have hne : e.1.2 ≠ e.1.1 := ne_of_gt e.2
      simp [hne]
    · funext k
      ext x
      simp [k.2]

private lemma singleEdgeEquiv_fst {v n : ℕ} (e : PermNetwork.Edge v)
    (g : Fin v → Equiv.Perm (Fin n)) :
    (singleEdgeEquiv e g).1 = PermNetwork.relative g e := rfl

private def dropCoordEquiv {v n : ℕ} (u₀ : Fin v) :
    (Fin v → Equiv.Perm (Fin n)) ≃
      Equiv.Perm (Fin n) × ({k : Fin v // k ≠ u₀} → Equiv.Perm (Fin n)) where
  toFun g := (g u₀, fun k => g k.1)
  invFun p k := if hk : k = u₀ then p.1 else p.2 ⟨k, hk⟩
  left_inv g := by
    ext k x
    by_cases hk : k = u₀ <;> simp [hk]
  right_inv p := by
    apply Prod.ext
    · simp
    · funext k
      ext x
      simp [k.2]

private lemma edge_exists_disjoint_vertex {v : ℕ} {e e' : PermNetwork.Edge v} (hne : e ≠ e') :
    ∃ u₀ : Fin v, u₀ ≠ e.1.1 ∧ u₀ ≠ e.1.2 ∧ (u₀ = e'.1.1 ∨ u₀ = e'.1.2) := by
  by_contra hall
  push Not at hall
  have h1 : e'.1.1 = e.1.1 ∨ e'.1.1 = e.1.2 := by
    have := hall e'.1.1
    tauto
  have h2 : e'.1.2 = e.1.1 ∨ e'.1.2 = e.1.2 := by
    have := hall e'.1.2
    tauto
  have he1 := e.2
  have he2 := e'.2
  apply hne
  apply Subtype.ext
  ext <;> omega

private lemma network_mean_one {v n : ℕ} (hn : 2 ≤ n) (S : Finset (PermNetwork.Edge v))
    (H : PermNetwork.Edge v → PermTensor.Square n)
    (hrow : ∀ e ∈ S, ∀ i, ∑ l, H e i l = 0) :
    PermEntries.mean (PermNetwork.density S H) = 1 := by
  let P : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hP0 : P ≠ 0 := (perm_card_pos n).ne'
  have hcard_pos : (0 : ℝ) < Fintype.card (Fin v → Equiv.Perm (Fin n)) := by
    exact_mod_cast Fintype.card_pos (α := Fin v → Equiv.Perm (Fin n))
  have hsum_e : ∀ e ∈ S, ∑ g : Fin v → Equiv.Perm (Fin n),
      PermEntries.score (H e) (PermNetwork.relative g e) = 0 := by
    intro e he
    have heq : (∑ g : Fin v → Equiv.Perm (Fin n),
        PermEntries.score (H e) (PermNetwork.relative g e)) =
        ∑ p : Equiv.Perm (Fin n) × ({k : Fin v // k ≠ e.1.1} → Equiv.Perm (Fin n)),
          PermEntries.score (H e) p.1 := by
      refine Fintype.sum_equiv (singleEdgeEquiv e) _ _ fun g => ?_
      rw [singleEdgeEquiv_fst]
    rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun _ _ => ?_
    simp only [PermEntries.score]
    calc ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, H e j (σ j)
      _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), H e j (σ j) := Finset.sum_comm
      _ = 0 := by
        refine Finset.sum_eq_zero fun j _ => ?_
        rw [sum_perm_apply (by omega) j (H e j), hrow e he j, mul_zero]
  simp only [PermEntries.mean, PermNetwork.density, Finset.sum_add_distrib, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one, ← Finset.mul_sum]
  have hsumS : ∑ g : Fin v → Equiv.Perm (Fin n), ∑ e ∈ S,
      PermEntries.score (H e) (PermNetwork.relative g e) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero hsum_e
  rw [hsumS, mul_zero, add_zero, div_self hcard_pos.ne']

private lemma network_edge_marginal {v n : ℕ} (hn : 2 ≤ n) (S : Finset (PermNetwork.Edge v))
    (H : PermNetwork.Edge v → PermTensor.Square n)
    (hrow : ∀ e ∈ S, ∀ i, ∑ l, H e i l = 0)
    (hcol : ∀ e ∈ S, ∀ l, ∑ i, H e i l = 0)
    {e : PermNetwork.Edge v} (he : e ∈ S) (i l : Fin n) :
    PermEntries.mean (fun g : Fin v → Equiv.Perm (Fin n) =>
      if (PermNetwork.relative g e) i = l then PermNetwork.density S H g else 0) =
      1 / (n : ℝ) + H e i l := by
  let P : ℝ := Fintype.card (Equiv.Perm (Fin n))
  have hP0 : P ≠ 0 := (perm_card_pos n).ne'
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  let Qv : ℝ := Fintype.card ({k : Fin v // k ≠ e.1.1} → Equiv.Perm (Fin n))
  have hcard_g : (Fintype.card (Fin v → Equiv.Perm (Fin n)) : ℝ) = P * Qv := by
    have h1 := Fintype.card_congr (singleEdgeEquiv e (n := n))
    rw [Fintype.card_prod] at h1
    simpa [P, Qv] using congrArg (Nat.cast (R := ℝ)) h1
  have hQv0 : Qv ≠ 0 := by
    have : (0 : ℝ) < P * Qv := by
      rw [← hcard_g]
      exact_mod_cast Fintype.card_pos (α := Fin v → Equiv.Perm (Fin n))
    exact right_ne_zero_of_mul this.ne'
  have h_one : ∑ g : Fin v → Equiv.Perm (Fin n),
      (if (PermNetwork.relative g e) i = l then (1 : ℝ) else 0) = P * Qv / (n : ℝ) := by
    have heq : (∑ g : Fin v → Equiv.Perm (Fin n),
        if (PermNetwork.relative g e) i = l then (1 : ℝ) else 0) =
        ∑ p : Equiv.Perm (Fin n) × ({k : Fin v // k ≠ e.1.1} → Equiv.Perm (Fin n)),
          if p.1 i = l then (1 : ℝ) else 0 := by
      refine Fintype.sum_equiv (singleEdgeEquiv e) _ _ fun g => ?_
      rw [singleEdgeEquiv_fst]
    rw [heq, Fintype.sum_prod_type]
    calc ∑ σ : Equiv.Perm (Fin n), ∑ _r : {k : Fin v // k ≠ e.1.1} → Equiv.Perm (Fin n),
          if σ i = l then (1 : ℝ) else 0
      _ = ∑ σ : Equiv.Perm (Fin n), if σ i = l then Qv else 0 := by
        refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> simp [Qv]
      _ = Qv * ∑ σ : Equiv.Perm (Fin n), if σ i = l then (1 : ℝ) else 0 := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun σ _ => by split_ifs <;> ring
      _ = Qv * ((Finset.univ.filter fun σ : Equiv.Perm (Fin n) => σ i = l).card : ℝ) := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      _ = Qv * (P / (n : ℝ)) := by rw [card_perm_apply_eq (by omega) i l]
      _ = P * Qv / (n : ℝ) := by ring
  have h_e : ∑ g : Fin v → Equiv.Perm (Fin n),
      (if (PermNetwork.relative g e) i = l then PermEntries.score (H e) (PermNetwork.relative g e) else 0) =
      (P * Qv / ((n : ℝ) - 1)) * H e i l := by
    have heq : (∑ g : Fin v → Equiv.Perm (Fin n),
        if (PermNetwork.relative g e) i = l then PermEntries.score (H e) (PermNetwork.relative g e) else 0) =
        ∑ p : Equiv.Perm (Fin n) × ({k : Fin v // k ≠ e.1.1} → Equiv.Perm (Fin n)),
          if p.1 i = l then PermEntries.score (H e) p.1 else 0 := by
      refine Fintype.sum_equiv (singleEdgeEquiv e) _ _ fun g => ?_
      rw [singleEdgeEquiv_fst]
    rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
    calc ∑ _r : {k : Fin v // k ≠ e.1.1} → Equiv.Perm (Fin n),
          ∑ σ : Equiv.Perm (Fin n), if σ i = l then PermEntries.score (H e) σ else 0
      _ = Qv * ∑ σ : Equiv.Perm (Fin n), if σ i = l then ∑ j, H e j (σ j) else 0 := by
        simp [Qv, PermEntries.score, Finset.sum_const, nsmul_eq_mul]
      _ = Qv * ((P / ((n : ℝ) - 1)) * H e i l) := by
        rw [sum_perm_if_apply_score hn (H e) (hrow e he) (hcol e he) i l]
      _ = (P * Qv / ((n : ℝ) - 1)) * H e i l := by ring
  have h_other : ∀ e' ∈ S, e' ≠ e →
      ∑ g : Fin v → Equiv.Perm (Fin n),
        (if (PermNetwork.relative g e) i = l then PermEntries.score (H e') (PermNetwork.relative g e') else 0) = 0 := by
    intro e' he' hne
    obtain ⟨u₀, hu₀1, hu₀2, hu₀_ep⟩ := edge_exists_disjoint_vertex hne.symm
    have heq : (∑ g : Fin v → Equiv.Perm (Fin n),
        if (PermNetwork.relative g e) i = l then PermEntries.score (H e') (PermNetwork.relative g e') else 0) =
        ∑ p : Equiv.Perm (Fin n) × ({k : Fin v // k ≠ u₀} → Equiv.Perm (Fin n)),
          let g := (dropCoordEquiv u₀).symm p
          if (PermNetwork.relative g e) i = l then PermEntries.score (H e') (PermNetwork.relative g e') else 0 := by
      refine Fintype.sum_equiv (dropCoordEquiv u₀) _ _ fun g => ?_
      simp
    rw [heq, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_eq_zero fun r _ => ?_
    have hrel_e : ∀ π : Equiv.Perm (Fin n),
        PermNetwork.relative ((dropCoordEquiv u₀).symm (π, r)) e =
        (r ⟨e.1.2, hu₀2.symm⟩)⁻¹ * r ⟨e.1.1, hu₀1.symm⟩ := by
      intro π
      simp [PermNetwork.relative, dropCoordEquiv, hu₀1.symm, hu₀2.symm]
    by_cases hcond : ((r ⟨e.1.2, hu₀2.symm⟩)⁻¹ * r ⟨e.1.1, hu₀1.symm⟩) i = l
    · have hif : ∀ π : Equiv.Perm (Fin n),
          (if (PermNetwork.relative ((dropCoordEquiv u₀).symm (π, r)) e) i = l then
            PermEntries.score (H e') (PermNetwork.relative ((dropCoordEquiv u₀).symm (π, r)) e') else 0) =
          PermEntries.score (H e') (PermNetwork.relative ((dropCoordEquiv u₀).symm (π, r)) e') := by
        intro π; rw [hrel_e π, if_pos hcond]
      simp_rw [hif]
      rcases hu₀_ep with hu1 | hu2
      · have hne2 : e'.1.2 ≠ u₀ := by rw [hu1]; exact ne_of_gt e'.2
        let α := r ⟨e'.1.2, hne2⟩
        let eqv : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) := Equiv.mulLeft α⁻¹
        have hrel' : ∀ π : Equiv.Perm (Fin n),
            PermNetwork.relative ((dropCoordEquiv u₀).symm (π, r)) e' = eqv π := by
          intro π
          simp [PermNetwork.relative, dropCoordEquiv, hu1, ne_of_gt e'.2, α, eqv]
        simp_rw [hrel']
        have hsum_σ : (∑ π : Equiv.Perm (Fin n), PermEntries.score (H e') (eqv π)) =
            ∑ σ : Equiv.Perm (Fin n), PermEntries.score (H e') σ :=
          Fintype.sum_equiv eqv _ _ fun _ => rfl
        rw [hsum_σ]
        calc ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, H e' j (σ j)
          _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), H e' j (σ j) := Finset.sum_comm
          _ = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [sum_perm_apply (by omega) j (H e' j), hrow e' he' j, mul_zero]
      · have hne1 : e'.1.1 ≠ u₀ := by rw [hu2]; exact ne_of_lt e'.2
        let α := r ⟨e'.1.1, hne1⟩
        let eqv : Equiv.Perm (Fin n) ≃ Equiv.Perm (Fin n) :=
          (Equiv.inv (Equiv.Perm (Fin n))).trans (Equiv.mulRight α)
        have hrel' : ∀ π : Equiv.Perm (Fin n),
            PermNetwork.relative ((dropCoordEquiv u₀).symm (π, r)) e' = eqv π := by
          intro π
          simp [PermNetwork.relative, dropCoordEquiv, hu2, ne_of_lt e'.2, α, eqv]
        simp_rw [hrel']
        have hsum_σ : (∑ π : Equiv.Perm (Fin n), PermEntries.score (H e') (eqv π)) =
            ∑ σ : Equiv.Perm (Fin n), PermEntries.score (H e') σ :=
          Fintype.sum_equiv eqv _ _ fun _ => rfl
        rw [hsum_σ]
        calc ∑ σ : Equiv.Perm (Fin n), ∑ j : Fin n, H e' j (σ j)
          _ = ∑ j : Fin n, ∑ σ : Equiv.Perm (Fin n), H e' j (σ j) := Finset.sum_comm
          _ = 0 := by
            refine Finset.sum_eq_zero fun j _ => ?_
            rw [sum_perm_apply (by omega) j (H e' j), hrow e' he' j, mul_zero]
    · refine Finset.sum_eq_zero fun π _ => ?_
      dsimp only
      rw [hrel_e π, if_neg hcond]
  simp only [PermEntries.mean, hcard_g]
  have hsplit : ∑ g : Fin v → Equiv.Perm (Fin n),
      (if (PermNetwork.relative g e) i = l then PermNetwork.density S H g else 0) =
      (∑ g : Fin v → Equiv.Perm (Fin n),
        if (PermNetwork.relative g e) i = l then (1 : ℝ) else 0) +
      ((n : ℝ) - 1) * ∑ e' ∈ S, ∑ g : Fin v → Equiv.Perm (Fin n),
        if (PermNetwork.relative g e) i = l then PermEntries.score (H e') (PermNetwork.relative g e') else 0 := by
    have hpt : ∀ g : Fin v → Equiv.Perm (Fin n),
        (if (PermNetwork.relative g e) i = l then PermNetwork.density S H g else 0) =
        (if (PermNetwork.relative g e) i = l then (1 : ℝ) else 0) +
        ((n : ℝ) - 1) * ∑ e' ∈ S,
          if (PermNetwork.relative g e) i = l then PermEntries.score (H e') (PermNetwork.relative g e') else 0 := by
      intro g
      by_cases hcond : (PermNetwork.relative g e) i = l
      · simp [hcond, PermNetwork.density]
      · simp [hcond]
    simp_rw [hpt, Finset.sum_add_distrib, ← Finset.mul_sum]
    congr 1
    rw [Finset.sum_comm]
  rw [hsplit, h_one]
  have hsumS : (∑ e' ∈ S, ∑ g : Fin v → Equiv.Perm (Fin n),
      if (PermNetwork.relative g e) i = l then PermEntries.score (H e') (PermNetwork.relative g e') else 0) =
      (P * Qv / ((n : ℝ) - 1)) * H e i l := by
    rw [Finset.sum_eq_single e]
    · exact h_e
    · intro e' he' hne
      exact h_other e' he' hne
    · intro hnot
      exfalso
      exact hnot he
  rw [hsumS]
  field_simp [hP0, hQv0, hn0, hn1]

private lemma network_pos_of_lower_bound {v n : ℕ} (hn : 2 ≤ n) (S : Finset (PermNetwork.Edge v))
    (H : PermNetwork.Edge v → PermTensor.Square n)
    (δ : PermNetwork.Edge v → ℝ)
    (hbound : ∀ e ∈ S, ∀ i l, -δ e ≤ H e i l)
    (hδ : (n : ℝ) * ((n : ℝ) - 1) * (∑ e ∈ S, δ e) < 1)
    (g : Fin v → Equiv.Perm (Fin n)) :
    0 < PermNetwork.density S H g := by
  have hn1 : (0 : ℝ) ≤ (n : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hsum : -((n : ℝ) * ∑ e ∈ S, δ e) ≤
      ∑ e ∈ S, PermEntries.score (H e) (PermNetwork.relative g e) := by
    calc -((n : ℝ) * ∑ e ∈ S, δ e)
      _ = ∑ e ∈ S, ∑ _j : Fin n, (-δ e) := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          mul_neg, Finset.sum_neg_distrib, ← Finset.mul_sum]
      _ ≤ ∑ e ∈ S, ∑ j : Fin n, H e j (PermNetwork.relative g e j) :=
        Finset.sum_le_sum fun e he => Finset.sum_le_sum fun j _ => hbound e he j _
  have hmul := mul_le_mul_of_nonneg_left hsum hn1
  have hdens : 1 + ((n : ℝ) - 1) * (-((n : ℝ) * ∑ e ∈ S, δ e)) ≤ PermNetwork.density S H g := by
    simpa [PermNetwork.density] using add_le_add_right hmul 1
  linarith

end Part3

end OMA.P_mo_423090

theorem OMA.solution : type_of% @OMA.S_mo_423090.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro n hn A hA
    dsimp only
    refine ⟨OMA.P_mo_423090.canonical_hasMargins hn A hA,
      fun U hU => OMA.P_mo_423090.canonical_energy_min hn A hA hU,
      OMA.P_mo_423090.weight_fits hn A hA,
      fun i l j b => OMA.P_mo_423090.weight_marginal_eq_canonical hn A hA i l j b,
      fun p hp => OMA.P_mo_423090.weight_l2_min hn A hA hp,
      fun ε hε hbound u => OMA.P_mo_423090.weight_pos_of_lower_bound hn A ε hε hbound u,
      fun ε => OMA.P_mo_423090.thin_props hn ε⟩
  · intro n A hp0
    exact OMA.P_mo_423090.support_lp_prop _ _ hp0
  · intro v n hn S H hrow hcol
    exact ⟨OMA.P_mo_423090.network_mean_one hn S H hrow,
      fun e he i l => OMA.P_mo_423090.network_edge_marginal hn S H hrow hcol he i l,
      fun δ hbound hδ g => OMA.P_mo_423090.network_pos_of_lower_bound hn S H δ hbound hδ g⟩

