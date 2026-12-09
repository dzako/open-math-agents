import OMAStatements.S_mo_142561
import Mathlib

namespace Mo142561Proof

open Filter BigOperators OMA.S_mo_142561
open scoped Topology

noncomputable section

/-- Single-coordinate joint probability mass `(1 + c * signValue a * signValue b) / 4`. -/
private def pairLaw (c : ℝ) (a b : Bool) : ℝ :=
  (1 + c * signValue a * signValue b) / 4

/-- Product of `n` i.i.d. single-coordinate pair laws. -/
private def prodLaw {n : ℕ} (c : ℝ) (x z : Signs n) : ℝ :=
  ∏ i : Fin n, pairLaw c (x i) (z i)

private lemma pairLaw_nonneg {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (a b : Bool) :
    0 ≤ pairLaw c a b := by
  cases a <;> cases b <;> simp [pairLaw, signValue] <;> linarith

private lemma prodLaw_nonneg {n : ℕ} {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (x z : Signs n) :
    0 ≤ prodLaw c x z :=
  Finset.prod_nonneg (fun i _ => pairLaw_nonneg hc0 hc1 (x i) (z i))

private lemma sum_pairLaw_right (c : ℝ) (a : Bool) :
    (∑ b : Bool, pairLaw c a b) = 1 / 2 := by
  cases a <;> simp [pairLaw, signValue] <;> ring

private lemma sum_pairLaw_left (c : ℝ) (b : Bool) :
    (∑ a : Bool, pairLaw c a b) = 1 / 2 := by
  cases b <;> simp [pairLaw, signValue] <;> ring

private lemma sum_pairLaw_total (c : ℝ) :
    (∑ a : Bool, ∑ b : Bool, pairLaw c a b) = 1 := by
  simp [pairLaw, signValue]
  ring

private lemma sum_pairLaw_sign_left (c : ℝ) :
    (∑ a : Bool, ∑ b : Bool, pairLaw c a b * signValue a) = 0 := by
  simp [pairLaw, signValue]
  ring

private lemma sum_pairLaw_sign_right (c : ℝ) :
    (∑ a : Bool, ∑ b : Bool, pairLaw c a b * signValue b) = 0 := by
  simp [pairLaw, signValue]

private lemma sum_pairLaw_sign_prod (c : ℝ) :
    (∑ a : Bool, ∑ b : Bool, pairLaw c a b * signValue a * signValue b) = c := by
  simp [pairLaw, signValue]
  ring

private lemma sum_prodLaw_right {n : ℕ} (c : ℝ) (x : Signs n) :
    (∑ z : Signs n, prodLaw c x z) = (1 / 2 : ℝ) ^ n := by
  unfold prodLaw
  rw [← Fintype.prod_sum (fun i b => pairLaw c (x i) b)]
  simp only [sum_pairLaw_right, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

private lemma sum_prodLaw_left {n : ℕ} (c : ℝ) (z : Signs n) :
    (∑ x : Signs n, prodLaw c x z) = (1 / 2 : ℝ) ^ n := by
  unfold prodLaw
  rw [← Fintype.prod_sum (fun i a => pairLaw c a (z i))]
  simp only [sum_pairLaw_left, Finset.prod_const, Finset.card_univ, Fintype.card_fin]

/-- Factor a double sum over `Signs n × Signs n` of a coordinatewise product into a product of
single-coordinate double sums. -/
private lemma sum_signs_prod {n : ℕ} {α : Type*} [CommSemiring α]
    (g : Fin n → Bool → Bool → α) :
    (∑ x : Signs n, ∑ z : Signs n, ∏ i : Fin n, g i (x i) (z i)) =
      ∏ i : Fin n, ∑ a : Bool, ∑ b : Bool, g i a b := by
  rw [← Fintype.sum_prod_type']
  let e : (Fin n → Bool × Bool) ≃ (Signs n × Signs n) :=
    { toFun := fun f => (fun i => (f i).1, fun i => (f i).2)
      invFun := fun p i => (p.1 i, p.2 i)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [← Equiv.sum_comp e]
  have h1 : (∑ f : Fin n → Bool × Bool, ∏ i : Fin n, g i (f i).1 (f i).2) =
      ∏ i : Fin n, ∑ p : Bool × Bool, g i p.1 p.2 :=
    (Fintype.prod_sum (fun i (p : Bool × Bool) => g i p.1 p.2)).symm
  rw [show (∑ f : Fin n → Bool × Bool, ∏ i : Fin n, g i ((e f).1 i) ((e f).2 i)) =
      ∑ f : Fin n → Bool × Bool, ∏ i : Fin n, g i (f i).1 (f i).2 from rfl]
  rw [h1]
  refine Finset.prod_congr rfl (fun i _ => ?_)
  exact Fintype.sum_prod_type (fun p : Bool × Bool => g i p.1 p.2)

/-- Covariance of `x i` and `z j` under `prodLaw c` is `c` if `i = j` and `0` otherwise. -/
private lemma sum_prodLaw_cov {n : ℕ} (c : ℝ) (i j : Fin n) :
    (∑ x : Signs n, ∑ z : Signs n, prodLaw c x z * signValue (x i) * signValue (z j)) =
      if i = j then c else 0 := by
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl]
    let g : Fin n → Bool → Bool → ℝ :=
      fun k a b => if k = i then pairLaw c a b * signValue a * signValue b else pairLaw c a b
    have hprod : ∀ x z : Signs n,
        prodLaw c x z * signValue (x i) * signValue (z i) = ∏ k : Fin n, g k (x k) (z k) := by
      intro x z
      unfold prodLaw
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
      have h1 : g i (x i) (z i) = pairLaw c (x i) (z i) * signValue (x i) * signValue (z i) := by
        simp [g]
      have h2 : ∏ k ∈ Finset.univ.erase i, g k (x k) (z k) =
          ∏ k ∈ Finset.univ.erase i, pairLaw c (x k) (z k) :=
        Finset.prod_congr rfl (fun k hk => by simp [g, Finset.ne_of_mem_erase hk])
      rw [h1, h2]
      ring
    simp_rw [hprod]
    rw [sum_signs_prod]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hgi : (∑ a : Bool, ∑ b : Bool, g i a b) = c := by
      simp only [g, if_pos rfl]
      exact sum_pairLaw_sign_prod c
    have hrest : ∏ k ∈ Finset.univ.erase i, (∑ a : Bool, ∑ b : Bool, g k a b) = 1 := by
      refine Finset.prod_eq_one (fun k hk => ?_)
      simp only [g, if_neg (Finset.ne_of_mem_erase hk)]
      exact sum_pairLaw_total c
    rw [hgi, hrest, mul_one]
  · rw [if_neg hij]
    let g : Fin n → Bool → Bool → ℝ := fun k a b =>
      if k = i then pairLaw c a b * signValue a
      else if k = j then pairLaw c a b * signValue b
      else pairLaw c a b
    have hprod : ∀ x z : Signs n,
        prodLaw c x z * signValue (x i) * signValue (z j) = ∏ k : Fin n, g k (x k) (z k) := by
      intro x z
      unfold prodLaw
      have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
          ← Finset.mul_prod_erase _ _ hj_mem,
          ← Finset.mul_prod_erase _ _ hj_mem]
      have hgi : g i (x i) (z i) = pairLaw c (x i) (z i) * signValue (x i) := by simp [g]
      have hgj : g j (x j) (z j) = pairLaw c (x j) (z j) * signValue (z j) := by
        simp [g, Ne.symm hij]
      have hrest : ∏ k ∈ (Finset.univ.erase i).erase j, g k (x k) (z k) =
          ∏ k ∈ (Finset.univ.erase i).erase j, pairLaw c (x k) (z k) := by
        refine Finset.prod_congr rfl (fun k hk => ?_)
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
        simp [g, hki, hkj]
      rw [hgi, hgj, hrest]
      ring
    simp_rw [hprod]
    rw [sum_signs_prod]
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hgi : (∑ a : Bool, ∑ b : Bool, g i a b) = 0 := by
      simp only [g, if_pos rfl]
      exact sum_pairLaw_sign_left c
    rw [hgi, zero_mul]

/-- The random-permutation coupling for parameter `c ∈ [0, 1]`. -/
private def permCoupling (c : ℝ) (n : ℕ) (x y z : Signs n) : ℝ :=
  (1 / (Nat.factorial n : ℝ)) *
    ∑ σ : Equiv.Perm (Fin n), if z = fun i => y (σ i) then prodLaw c x z else 0

/-- The marginal row law `(x, y)` obtained from `permCoupling`. -/
private def permModel (c : ℝ) : Laws :=
  fun n x y => ∑ z : Signs n, permCoupling c n x y z

private lemma permModel_eq_perm_sum (c : ℝ) (n : ℕ) (x y : Signs n) :
    permModel c n x y =
      (1 / (Nat.factorial n : ℝ)) *
        ∑ σ : Equiv.Perm (Fin n), prodLaw c x (fun i => y (σ i)) := by
  unfold permModel permCoupling
  rw [← Finset.mul_sum, Finset.sum_comm]
  congr 1
  refine Finset.sum_congr rfl (fun σ _ => ?_)
  simp

private lemma permModel_admitsIndependentPairing {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    {n : ℕ} (_hn : 0 < n) : AdmitsIndependentPairing c (permModel c n) := by
  refine ⟨permCoupling c n, ?_, ?_, ?_, ?_⟩
  · intro x y z
    unfold permCoupling
    refine mul_nonneg (by positivity) (Finset.sum_nonneg (fun σ _ => ?_))
    split_ifs
    · exact prodLaw_nonneg hc0 hc1 x z
    · exact le_rfl
  · intro x y
    rfl
  · intro x z
    unfold permCoupling
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        (∑ y : Signs n, if z = fun i => y (σ i) then prodLaw c x z else 0) = prodLaw c x z := by
      intro σ
      rw [Finset.sum_eq_single (fun i => z (σ.symm i))]
      · have hfun : z = fun i => z (σ.symm (σ i)) := by
          funext i; simp
        rw [if_pos hfun]
      · intro y _ hy
        rw [if_neg]
        intro heq
        apply hy
        funext i
        have := congr_fun heq (σ.symm i)
        simpa using this.symm
      · intro h; exact absurd (Finset.mem_univ _) h
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
    rfl
  · intro x y z hpos
    unfold permCoupling at hpos
    have hsum_pos : 0 < ∑ σ : Equiv.Perm (Fin n), if z = fun i => y (σ i) then prodLaw c x z else 0 := by
      by_contra hle
      push Not at hle
      have : (1 / (Nat.factorial n : ℝ)) *
          (∑ σ : Equiv.Perm (Fin n), if z = fun i => y (σ i) then prodLaw c x z else 0) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by positivity) hle
      linarith
    obtain ⟨σ, _, hσ⟩ := Finset.exists_ne_zero_of_sum_ne_zero (ne_of_gt hsum_pos)
    by_cases heq : z = fun i => y (σ i)
    · exact ⟨σ, fun i => congr_fun heq i⟩
    · simp [heq] at hσ

private lemma card_perm_apply_eq : ∀ (n : ℕ), 0 < n → ∀ (i j : Fin n),
    (Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => σ i = j)).card =
      Nat.factorial (n - 1) := by
  intro n hn
  cases n with
  | zero => omega
  | succ m =>
    intro i j
    simp only [Nat.add_sub_cancel]
    let sw1 : Equiv.Perm (Fin (m + 1)) := Equiv.swap i 0
    let sw2 : Equiv.Perm (Fin (m + 1)) := Equiv.swap j 0
    let e1 : {σ : Equiv.Perm (Fin (m + 1)) // σ i = j} ≃
        {τ : Equiv.Perm (Fin (m + 1)) // τ 0 = 0} :=
      { toFun := fun ⟨σ, hσ⟩ => ⟨sw2 * σ * sw1, by simp [sw1, sw2, hσ]⟩
        invFun := fun ⟨τ, hτ⟩ => ⟨sw2 * τ * sw1, by simp [sw1, sw2, hτ]⟩
        left_inv := fun ⟨σ, _⟩ => by ext x; simp [sw1, sw2]
        right_inv := fun ⟨τ, _⟩ => by ext x; simp [sw1, sw2] }
    let e2 : {τ : Equiv.Perm (Fin (m + 1)) // τ 0 = 0} ≃ Equiv.Perm (Fin m) :=
      { toFun := fun ⟨τ, _⟩ => (Equiv.Perm.decomposeFin τ).2
        invFun := fun ρ => ⟨Equiv.Perm.decomposeFin.symm (0, ρ), by
          simp [Equiv.Perm.decomposeFin_symm_apply_zero]⟩
        left_inv := fun ⟨τ, hτ⟩ => by
          apply Subtype.ext
          dsimp only
          have hfst : (Equiv.Perm.decomposeFin τ).1 = 0 := by
            simpa [Equiv.Perm.decomposeFin] using hτ
          have hpair : (0, (Equiv.Perm.decomposeFin τ).2) = Equiv.Perm.decomposeFin τ :=
            Prod.ext hfst.symm rfl
          rw [hpair, Equiv.symm_apply_apply]
        right_inv := fun ρ => by
          simp }
    have hcard_eq : (Finset.univ.filter (fun σ : Equiv.Perm (Fin (m + 1)) => σ i = j)).card =
        Fintype.card (Equiv.Perm (Fin m)) := by
      rw [← Fintype.card_subtype]
      exact Fintype.card_congr (e1.trans e2)
    rw [hcard_eq, Fintype.card_perm, Fintype.card_fin]

private lemma permModel_sourceHypotheses {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    SourceHypotheses c (permModel c) := by
  intro n hn
  have hfac : (Nat.factorial n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    rw [permModel_eq_perm_sum]
    exact mul_nonneg (by positivity) (Finset.sum_nonneg (fun σ _ => prodLaw_nonneg hc0 hc1 _ _))
  · intro x
    simp_rw [permModel_eq_perm_sum]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        (∑ y : Signs n, prodLaw c x (fun i => y (σ i))) = (1 / 2 : ℝ) ^ n := by
      intro σ
      let e : Signs n ≃ Signs n := Equiv.arrowCongr σ (Equiv.refl Bool)
      have he : ∀ y : Signs n, (fun i => y (σ i)) = e.symm y := fun _ => rfl
      simp_rw [he]
      rw [Equiv.sum_comp e.symm]
      exact sum_prodLaw_right c x
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hfac]
  · intro y
    simp_rw [permModel_eq_perm_sum]
    rw [← Finset.mul_sum, Finset.sum_comm]
    have hinner : ∀ σ : Equiv.Perm (Fin n),
        (∑ x : Signs n, prodLaw c x (fun i => y (σ i))) = (1 / 2 : ℝ) ^ n :=
      fun σ => sum_prodLaw_left c _
    simp_rw [hinner]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin, nsmul_eq_mul]
    field_simp [hfac]
  · intro i j
    simp_rw [permModel_eq_perm_sum]
    have hrewrite : ∀ x y : Signs n,
        ((1 / (Nat.factorial n : ℝ)) *
          ∑ σ : Equiv.Perm (Fin n), prodLaw c x (fun k => y (σ k))) *
          signValue (x i) * signValue (y j) =
        (1 / (Nat.factorial n : ℝ)) *
          ∑ σ : Equiv.Perm (Fin n), prodLaw c x (fun k => y (σ k)) *
            signValue (x i) * signValue (y j) := by
      intro x y
      rw [mul_assoc, mul_assoc, Finset.sum_mul]
      congr 1
      refine Finset.sum_congr rfl (fun σ _ => by ring)
    simp_rw [hrewrite, ← Finset.mul_sum]
    rw [Finset.sum_comm]
    have hswap : (∑ y : Signs n, ∑ x : Signs n, ∑ σ : Equiv.Perm (Fin n),
          prodLaw c x (fun k => y (σ k)) * signValue (x i) * signValue (y j)) =
        ∑ σ : Equiv.Perm (Fin n), ∑ x : Signs n, ∑ y : Signs n,
          prodLaw c x (fun k => y (σ k)) * signValue (x i) * signValue (y j) := by
      calc (∑ y : Signs n, ∑ x : Signs n, ∑ σ : Equiv.Perm (Fin n),
              prodLaw c x (fun k => y (σ k)) * signValue (x i) * signValue (y j))
          = ∑ y : Signs n, ∑ σ : Equiv.Perm (Fin n), ∑ x : Signs n,
              prodLaw c x (fun k => y (σ k)) * signValue (x i) * signValue (y j) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
        _ = ∑ σ : Equiv.Perm (Fin n), ∑ y : Signs n, ∑ x : Signs n,
              prodLaw c x (fun k => y (σ k)) * signValue (x i) * signValue (y j) :=
            Finset.sum_comm
        _ = ∑ σ : Equiv.Perm (Fin n), ∑ x : Signs n, ∑ y : Signs n,
              prodLaw c x (fun k => y (σ k)) * signValue (x i) * signValue (y j) :=
            Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
    rw [hswap]
    have hterm : ∀ σ : Equiv.Perm (Fin n),
        (∑ x : Signs n, ∑ y : Signs n,
          prodLaw c x (fun k => y (σ k)) * signValue (x i) * signValue (y j)) =
        if σ i = j then c else 0 := by
      intro σ
      let e : Signs n ≃ Signs n :=
        { toFun := fun y k => y (σ k)
          invFun := fun z k => z (σ.symm k)
          left_inv := fun y => by funext k; simp
          right_inv := fun z => by funext k; simp }
      have hinner : ∀ x : Signs n,
          (∑ y : Signs n, prodLaw c x (fun k => y (σ k)) * signValue (x i) * signValue (y j)) =
          ∑ z : Signs n, prodLaw c x z * signValue (x i) * signValue (z (σ.symm j)) := by
        intro x
        symm
        rw [← Equiv.sum_comp e]
        refine Finset.sum_congr rfl (fun y _ => ?_)
        have hy : e y (σ.symm j) = y j := by
          change y (σ (σ.symm j)) = y j
          simp
        rw [hy]
        rfl
      simp_rw [hinner]
      rw [sum_prodLaw_cov c i (σ.symm j)]
      by_cases hσ : σ i = j
      · have h1 : i = σ.symm j := by rw [← hσ, Equiv.symm_apply_apply]
        simp [h1]
      · have h1 : i ≠ σ.symm j := fun h => hσ (by rw [h, Equiv.apply_symm_apply])
        simp [hσ, h1]
    simp_rw [hterm]
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul]
    rw [card_perm_apply_eq n hn i j]
    have hfac_split : Nat.factorial n = n * Nat.factorial (n - 1) := by
      cases n with
      | zero => omega
      | succ m => simp [Nat.factorial_succ]
    have hfac_sub : (Nat.factorial (n - 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    rw [hfac_split, Nat.cast_mul]
    field_simp [hn_ne, hfac_sub]

/-- Single-coordinate characteristic function identity. -/
private lemma sum_pairLaw_exp (c u v : ℝ) :
    (∑ a : Bool, ∑ b : Bool,
      (pairLaw c a b : ℂ) *
        Complex.exp (Complex.I * ((u * signValue a + v * signValue b : ℝ) : ℂ))) =
      (((1 + c) / 2 * Real.cos (u + v) + (1 - c) / 2 * Real.cos (u - v) : ℝ) : ℂ) := by
  have hcos : ∀ θ : ℝ,
      Complex.exp (Complex.I * (θ : ℂ)) + Complex.exp (Complex.I * ((-θ : ℝ) : ℂ)) =
        2 * ((Real.cos θ : ℝ) : ℂ) := by
    intro θ
    rw [Complex.ofReal_cos, Complex.cos]
    push_cast
    have h1 : Complex.I * (θ : ℂ) = (θ : ℂ) * Complex.I := mul_comm _ _
    have h2 : Complex.I * -(θ : ℂ) = -((θ : ℂ) * Complex.I) := by ring
    rw [h1, h2]
    ring
  simp only [Fintype.sum_bool, pairLaw, signValue, ite_true, Bool.false_eq_true, ite_false]
  have h1 : Complex.I * ((u * 1 + v * 1 : ℝ) : ℂ) = Complex.I * ((u + v : ℝ) : ℂ) := by
    push_cast; ring
  have h2 : Complex.I * ((u * (-1) + v * (-1) : ℝ) : ℂ) = Complex.I * ((-(u + v) : ℝ) : ℂ) := by
    push_cast; ring
  have h3 : Complex.I * ((u * 1 + v * (-1) : ℝ) : ℂ) = Complex.I * ((u - v : ℝ) : ℂ) := by
    push_cast; ring
  have h4 : Complex.I * ((u * (-1) + v * 1 : ℝ) : ℂ) = Complex.I * ((-(u - v) : ℝ) : ℂ) := by
    push_cast; ring
  rw [h1, h2, h3, h4]
  have hp := hcos (u + v)
  have hm := hcos (u - v)
  simp only [Complex.ofReal_div, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
    Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_ofNat] at hp hm ⊢
  linear_combination ((1 + (c : ℂ)) / 4) * hp + ((1 - (c : ℂ)) / 4) * hm

/-- If `p` admits an independent pairing with parameter `c`, its joint characteristic function
equals the `n`-th power of the single-coordinate characteristic function. -/
private lemma sumsChar_eq_pow_of_admitsIndependentPairing {n : ℕ} {c : ℝ} {p : RowLaw n}
    (h : AdmitsIndependentPairing c p) (s t : ℝ) :
    sumsChar p s t =
      ((((1 + c) / 2 * Real.cos ((s + t) / Real.sqrt n) +
        (1 - c) / 2 * Real.cos ((s - t) / Real.sqrt n) : ℝ) : ℂ)) ^ n := by
  obtain ⟨w, hw_nonneg, hw_xy, hw_xz, hw_perm⟩ := h
  unfold sumsChar
  have h1 : (∑ x : Signs n, ∑ y : Signs n,
        (p x y : ℂ) * Complex.exp (Complex.I * (((s * rowSum x + t * rowSum y) / Real.sqrt n : ℝ) : ℂ))) =
      ∑ x : Signs n, ∑ z : Signs n,
        (prodLaw c x z : ℂ) *
          Complex.exp (Complex.I * (((s * rowSum x + t * rowSum z) / Real.sqrt n : ℝ) : ℂ)) := by
    calc (∑ x : Signs n, ∑ y : Signs n,
            (p x y : ℂ) * Complex.exp (Complex.I * (((s * rowSum x + t * rowSum y) / Real.sqrt n : ℝ) : ℂ)))
        = ∑ x : Signs n, ∑ y : Signs n, ∑ z : Signs n,
            (w x y z : ℂ) * Complex.exp (Complex.I * (((s * rowSum x + t * rowSum y) / Real.sqrt n : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ => ?_))
          rw [← hw_xy x y, Complex.ofReal_sum, Finset.sum_mul]
      _ = ∑ x : Signs n, ∑ y : Signs n, ∑ z : Signs n,
            (w x y z : ℂ) * Complex.exp (Complex.I * (((s * rowSum x + t * rowSum z) / Real.sqrt n : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun y _ =>
            Finset.sum_congr rfl (fun z _ => ?_)))
          by_cases hpos : 0 < w x y z
          · obtain ⟨σ, hσ⟩ := hw_perm x y z hpos
            have hrow : rowSum z = rowSum y := by
              unfold rowSum
              simp_rw [hσ]
              exact Equiv.sum_comp σ (fun i => signValue (y i))
            rw [hrow]
          · have hzero : w x y z = 0 := le_antisymm (not_lt.mp hpos) (hw_nonneg x y z)
            simp [hzero]
      _ = ∑ x : Signs n, ∑ z : Signs n, ∑ y : Signs n,
            (w x y z : ℂ) * Complex.exp (Complex.I * (((s * rowSum x + t * rowSum z) / Real.sqrt n : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl (fun _ _ => Finset.sum_comm)
      _ = ∑ x : Signs n, ∑ z : Signs n,
            (prodLaw c x z : ℂ) *
              Complex.exp (Complex.I * (((s * rowSum x + t * rowSum z) / Real.sqrt n : ℝ) : ℂ)) := by
          refine Finset.sum_congr rfl (fun x _ => Finset.sum_congr rfl (fun z _ => ?_))
          rw [← Finset.sum_mul, ← Complex.ofReal_sum, hw_xz x z]
          rfl
  rw [h1]
  have hfactor : ∀ x z : Signs n,
      (prodLaw c x z : ℂ) *
        Complex.exp (Complex.I * (((s * rowSum x + t * rowSum z) / Real.sqrt n : ℝ) : ℂ)) =
      ∏ i : Fin n, ((pairLaw c (x i) (z i) : ℂ) *
        Complex.exp (Complex.I *
          (((s / Real.sqrt n) * signValue (x i) + (t / Real.sqrt n) * signValue (z i) : ℝ) : ℂ))) := by
    intro x z
    unfold prodLaw
    rw [Complex.ofReal_prod, Finset.prod_mul_distrib, ← Complex.exp_sum]
    congr 2
    unfold rowSum
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib, Finset.sum_div]
    rw [Complex.ofReal_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    push_cast
    ring
  simp_rw [hfactor]
  rw [sum_signs_prod (fun _ a b => (pairLaw c a b : ℂ) *
    Complex.exp (Complex.I *
      (((s / Real.sqrt n) * signValue a + (t / Real.sqrt n) * signValue b : ℝ) : ℂ)))]
  have hcoord :
      (∑ a : Bool, ∑ b : Bool, (pairLaw c a b : ℂ) *
        Complex.exp (Complex.I *
          (((s / Real.sqrt n) * signValue a + (t / Real.sqrt n) * signValue b : ℝ) : ℂ))) =
      (((1 + c) / 2 * Real.cos ((s + t) / Real.sqrt n) +
        (1 - c) / 2 * Real.cos ((s - t) / Real.sqrt n) : ℝ) : ℂ) := by
    rw [sum_pairLaw_exp c (s / Real.sqrt n) (t / Real.sqrt n)]
    have h1' : s / Real.sqrt n + t / Real.sqrt n = (s + t) / Real.sqrt n := by ring
    have h2' : s / Real.sqrt n - t / Real.sqrt n = (s - t) / Real.sqrt n := by ring
    rw [h1', h2']
  rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, hcoord]

/-- Elementary limit: `n * (cos (u / √n) - 1) → -u² / 2` as `n → ∞`. -/
private lemma tendsto_nat_mul_cos_sub_one (u : ℝ) :
    Tendsto (fun n : ℕ => (n : ℝ) * (Real.cos (u / Real.sqrt (n : ℝ)) - 1)) atTop
      (𝓝 (-(u ^ 2 / 2))) := by
  by_cases hu : u = 0
  · subst hu
    have h0 : (fun n : ℕ => (n : ℝ) * (Real.cos (0 / Real.sqrt (n : ℝ)) - 1)) = fun _ => 0 := by
      funext n; simp [Real.cos_zero]
    rw [h0]
    norm_num
  · have hsin : Tendsto (fun x : ℝ => Real.sin x / x) (𝓝[≠] 0) (𝓝 1) := by
      have hd := Real.hasDerivAt_sin 0
      rw [hasDerivAt_iff_tendsto_slope_zero] at hd
      simpa [Real.sin_zero, Real.cos_zero, div_eq_inv_mul] using hd
    have harg : Tendsto (fun n : ℕ => u / (2 * Real.sqrt (n : ℝ))) atTop (𝓝[≠] 0) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨?_, ?_⟩
      · have hsq : Tendsto (fun n : ℕ => 2 * Real.sqrt (n : ℝ)) atTop atTop :=
          (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by norm_num)
        exact tendsto_const_nhds.div_atTop hsq
      · filter_upwards [eventually_gt_atTop 0] with n hn
        have hsq : Real.sqrt (n : ℝ) ≠ 0 := by positivity
        exact div_ne_zero hu (mul_ne_zero (by norm_num) hsq)
    have hcomp : Tendsto (fun n : ℕ => (Real.sin (u / (2 * Real.sqrt (n : ℝ))) /
        (u / (2 * Real.sqrt (n : ℝ)))) ^ 2) atTop (𝓝 1) := by
      have h1 := (hsin.comp harg).pow 2
      simpa using h1
    have hlim := hcomp.const_mul (-(u ^ 2 / 2))
    rw [mul_one] at hlim
    refine hlim.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hsq_pos : 0 < Real.sqrt (n : ℝ) := by positivity
    have hsq_sq : (Real.sqrt (n : ℝ)) ^ 2 = (n : ℝ) := Real.sq_sqrt (Nat.cast_nonneg n)
    have hcos : Real.cos (u / Real.sqrt (n : ℝ)) - 1 =
        -2 * (Real.sin (u / (2 * Real.sqrt (n : ℝ)))) ^ 2 := by
      have hhalf : u / Real.sqrt (n : ℝ) = 2 * (u / (2 * Real.sqrt (n : ℝ))) := by ring
      rw [hhalf, Real.cos_two_mul']
      have := Real.sin_sq_add_cos_sq (u / (2 * Real.sqrt (n : ℝ)))
      linarith
    rw [hcos]
    field_simp [hu, ne_of_gt hsq_pos]
    rw [hsq_sq]
    ring

/-- Power limit: `((1+c)/2 cos((s+t)/√n) + (1-c)/2 cos((s-t)/√n))^n → exp(-(s² + 2cst + t²)/2)`. -/
private lemma tendsto_bivar_cos_pow (c s t : ℝ) :
    Tendsto
      (fun n : ℕ =>
        ((1 + c) / 2 * Real.cos ((s + t) / Real.sqrt (n : ℝ)) +
         (1 - c) / 2 * Real.cos ((s - t) / Real.sqrt (n : ℝ))) ^ n)
      atTop (𝓝 (Real.exp (-(s ^ 2 + 2 * c * s * t + t ^ 2) / 2))) := by
  let f : ℕ → ℝ := fun n =>
    (1 + c) / 2 * Real.cos ((s + t) / Real.sqrt (n : ℝ)) +
    (1 - c) / 2 * Real.cos ((s - t) / Real.sqrt (n : ℝ))
  let L : ℝ := -(s ^ 2 + 2 * c * s * t + t ^ 2) / 2
  have hnf : Tendsto (fun n : ℕ => (n : ℝ) * (f n - 1)) atTop (𝓝 L) := by
    have h1 := (tendsto_nat_mul_cos_sub_one (s + t)).const_mul ((1 + c) / 2)
    have h2 := (tendsto_nat_mul_cos_sub_one (s - t)).const_mul ((1 - c) / 2)
    have hsum := h1.add h2
    have hL : (1 + c) / 2 * -((s + t) ^ 2 / 2) + (1 - c) / 2 * -((s - t) ^ 2 / 2) = L := by
      dsimp only [L]; ring
    rw [hL] at hsum
    refine hsum.congr (fun n => ?_)
    dsimp only [f]
    ring
  have hf_sub : Tendsto (fun n : ℕ => f n - 1) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have hmul := hinv.mul hnf
    rw [zero_mul] at hmul
    refine hmul.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    have hn' : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp hn)
    field_simp [hn']
  have hf_one : Tendsto f atTop (𝓝 1) := by
    have := hf_sub.add_const (1 : ℝ)
    simpa using this
  have hf_pos : ∀ᶠ n : ℕ in atTop, 0 < f n :=
    hf_one.eventually (Ioi_mem_nhds (by norm_num : (0 : ℝ) < 1))
  have hlog : Tendsto (fun n : ℕ => (n : ℝ) * Real.log (f n)) atTop (𝓝 L) := by
    have hderiv : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
      have h1 : HasDerivAt (fun x : ℝ => 1 + x) 1 0 := (hasDerivAt_id 0).const_add 1
      have h2 := h1.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
      simpa using h2
    have hslope : Tendsto (fun x : ℝ => Real.log (1 + x) / x) (𝓝[≠] 0) (𝓝 1) := by
      rw [hasDerivAt_iff_tendsto_slope_zero] at hderiv
      simpa [Real.log_one, div_eq_inv_mul] using hderiv
    have hq : Tendsto (fun n : ℕ => if f n = 1 then (1 : ℝ) else Real.log (f n) / (f n - 1))
        atTop (𝓝 1) := by
      rw [Metric.tendsto_nhds]
      intro ε hε
      rw [Metric.tendsto_nhdsWithin_nhds] at hslope
      obtain ⟨δ, hδ, hslope_bound⟩ := hslope ε hε
      rw [Metric.tendsto_nhds] at hf_sub
      filter_upwards [hf_sub δ hδ] with n hn
      by_cases h1 : f n = 1
      · simp [h1, hε]
      · simp only [if_neg h1]
        have hne : f n - 1 ≠ 0 := sub_ne_zero.mpr h1
        have hdist : dist (f n - 1) 0 < δ := hn
        have hres := hslope_bound hne hdist
        simpa [add_sub_cancel] using hres
    have hprod := hq.mul hnf
    rw [one_mul] at hprod
    refine hprod.congr (fun n => ?_)
    by_cases h1 : f n = 1
    · simp [h1, Real.log_one]
    · simp only [if_neg h1]
      have hne : f n - 1 ≠ 0 := sub_ne_zero.mpr h1
      field_simp [hne]
  have hexp := Real.continuous_exp.continuousAt.tendsto.comp hlog
  refine hexp.congr' ?_
  filter_upwards [hf_pos] with n hn
  change Real.exp ((n : ℝ) * Real.log (f n)) = f n ^ n
  rw [← Real.rpow_natCast (f n) n, Real.rpow_def_of_pos hn, mul_comm]

/-- Part 2: Every law admitting independent pairings for all `n > 0` has the bivariate Gaussian
limit with covariance `c`. -/
private lemma gaussianLimit_of_admitsIndependentPairing {c : ℝ} {p : Laws}
    (hp : ∀ n : ℕ, 0 < n → AdmitsIndependentPairing c (p n)) :
    GaussianLimit c p := by
  intro s t
  have hreal := tendsto_bivar_cos_pow c s t
  have hcomplex := Complex.continuous_ofReal.continuousAt.tendsto.comp hreal
  refine hcomplex.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  change (((((1 + c) / 2 * Real.cos ((s + t) / Real.sqrt (n : ℝ)) +
    (1 - c) / 2 * Real.cos ((s - t) / Real.sqrt (n : ℝ))) ^ n : ℝ) : ℂ)) = sumsChar (p n) s t
  rw [sumsChar_eq_pow_of_admitsIndependentPairing (hp n hn) s t]
  push_cast
  rfl

/-- Mixture model `c * permModel 1 + (1 - c) * permModel 0` for the counterexample when `0 < c < 1`. -/
private def mixModel (c : ℝ) : Laws :=
  fun n x y => c * permModel 1 n x y + (1 - c) * permModel 0 n x y

private lemma mixModel_sourceHypotheses {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c ≤ 1) :
    SourceHypotheses c (mixModel c) := by
  have h1 := permModel_sourceHypotheses (c := 1) (by norm_num) le_rfl
  have h0 := permModel_sourceHypotheses (c := 0) le_rfl (by norm_num)
  intro n hn
  obtain ⟨h1_nn, h1_x, h1_y, h1_cov⟩ := h1 n hn
  obtain ⟨h0_nn, h0_x, h0_y, h0_cov⟩ := h0 n hn
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x y
    exact add_nonneg (mul_nonneg hc0 (h1_nn x y)) (mul_nonneg (by linarith) (h0_nn x y))
  · intro x
    simp only [mixModel, Finset.sum_add_distrib, ← Finset.mul_sum, h1_x x, h0_x x]
    ring
  · intro y
    simp only [mixModel, Finset.sum_add_distrib, ← Finset.mul_sum, h1_y y, h0_y y]
    ring
  · intro i j
    have hsplit : ∀ x y : Signs n,
        mixModel c n x y * signValue (x i) * signValue (y j) =
        c * (permModel 1 n x y * signValue (x i) * signValue (y j)) +
        (1 - c) * (permModel 0 n x y * signValue (x i) * signValue (y j)) := by
      intro x y; unfold mixModel; ring
    simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [h1_cov i j, h0_cov i j]
    ring

private lemma mixModel_not_gaussianLimit {c : ℝ} (hc0 : 0 < c) (hc1 : c < 1) :
    ¬ GaussianLimit c (mixModel c) := by
  intro hgauss
  have hlim_mix := hgauss 1 1
  have hlim1 : Tendsto (fun n : ℕ => sumsChar (permModel 1 n) 1 1) atTop
      (𝓝 ((Real.exp (-2) : ℝ) : ℂ)) := by
    have h := gaussianLimit_of_admitsIndependentPairing (c := 1) (p := permModel 1)
      (fun n hn => permModel_admitsIndependentPairing (by norm_num) le_rfl hn) 1 1
    have hval : -((1 : ℝ) ^ 2 + 2 * 1 * 1 * 1 + 1 ^ 2) / 2 = -2 := by ring
    rwa [hval] at h
  have hlim0 : Tendsto (fun n : ℕ => sumsChar (permModel 0 n) 1 1) atTop
      (𝓝 ((Real.exp (-1) : ℝ) : ℂ)) := by
    have h := gaussianLimit_of_admitsIndependentPairing (c := 0) (p := permModel 0)
      (fun n hn => permModel_admitsIndependentPairing le_rfl (by norm_num) hn) 1 1
    have hval : -((1 : ℝ) ^ 2 + 2 * 0 * 1 * 1 + 1 ^ 2) / 2 = -1 := by ring
    rwa [hval] at h
  have hlim_actual : Tendsto (fun n : ℕ => sumsChar (mixModel c n) 1 1) atTop
      (𝓝 (((c * Real.exp (-2) + (1 - c) * Real.exp (-1) : ℝ) : ℂ))) := by
    have hcomb := (hlim1.const_mul (c : ℂ)).add (hlim0.const_mul ((1 - c : ℝ) : ℂ))
    have htarget : (c : ℂ) * ((Real.exp (-2) : ℝ) : ℂ) +
        ((1 - c : ℝ) : ℂ) * ((Real.exp (-1) : ℝ) : ℂ) =
        ((c * Real.exp (-2) + (1 - c) * Real.exp (-1) : ℝ) : ℂ) := by
      push_cast; ring
    rw [htarget] at hcomb
    refine hcomb.congr (fun n => ?_)
    unfold sumsChar mixModel
    simp only [Complex.ofReal_add, Complex.ofReal_mul, add_mul, Finset.sum_add_distrib,
      mul_assoc, ← Finset.mul_sum]
  have heq := tendsto_nhds_unique hlim_mix hlim_actual
  have heq_real : Real.exp (-((1 : ℝ) ^ 2 + 2 * c * 1 * 1 + 1 ^ 2) / 2) =
      c * Real.exp (-2) + (1 - c) * Real.exp (-1) :=
    Complex.ofReal_injective heq
  have hstrict := strictConvexOn_exp.2 (Set.mem_univ (-2 : ℝ)) (Set.mem_univ (-1 : ℝ))
    (by norm_num : (-2 : ℝ) ≠ -1) hc0 (by linarith : 0 < 1 - c) (by ring : c + (1 - c) = 1)
  have harg : c • (-2 : ℝ) + (1 - c) • (-1 : ℝ) = -((1 : ℝ) ^ 2 + 2 * c * 1 * 1 + 1 ^ 2) / 2 := by
    simp only [smul_eq_mul]; ring
  rw [harg] at hstrict
  simp only [smul_eq_mul] at hstrict
  linarith

private lemma main_proof :
    ∀ c : ℝ, 0 < c → c ≤ 1 →
      (∃ p : Laws, SourceHypotheses c p ∧
        ∀ n : ℕ, 0 < n → AdmitsIndependentPairing c (p n)) ∧
      (∀ p : Laws, SourceHypotheses c p →
        (∀ n : ℕ, 0 < n → AdmitsIndependentPairing c (p n)) → GaussianLimit c p) ∧
      (c < 1 → ∃ p : Laws, SourceHypotheses c p ∧ ¬ GaussianLimit c p) := by
  intro c hc0 hc1
  refine ⟨?_, ?_, ?_⟩
  · exact ⟨permModel c, permModel_sourceHypotheses (le_of_lt hc0) hc1,
      fun n hn => permModel_admitsIndependentPairing (le_of_lt hc0) hc1 hn⟩
  · intro p _ hp
    exact gaussianLimit_of_admitsIndependentPairing hp
  · intro hlt
    exact ⟨mixModel c, mixModel_sourceHypotheses (le_of_lt hc0) hc1,
      mixModel_not_gaussianLimit hc0 hlt⟩

end

end Mo142561Proof

theorem OMA.solution : type_of% @OMA.S_mo_142561.main :=
  Mo142561Proof.main_proof
