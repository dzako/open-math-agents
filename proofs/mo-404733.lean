import OMAStatements.S_mo_404733

namespace OMA.S_mo_404733_Proof

open OMA.S_mo_404733 BigOperators
open scoped Matrix

-- ============================================================================
-- Section 1: Zolotarev's lemma for arbitrary odd n ≥ 1
-- ============================================================================

private def mulPermZMod {n : ℕ} (u : (ZMod n)ˣ) : Equiv.Perm (ZMod n) where
  toFun x := (u : ZMod n) * x
  invFun x := ((u⁻¹ : (ZMod n)ˣ) : ZMod n) * x
  left_inv x := by simp [← mul_assoc]
  right_inv x := by simp [← mul_assoc]

@[simp] private lemma mulPermZMod_apply {n : ℕ} (u : (ZMod n)ˣ) (x : ZMod n) :
    mulPermZMod u x = (u : ZMod n) * x := rfl

private lemma mulPermZMod_one (n : ℕ) : mulPermZMod (1 : (ZMod n)ˣ) = 1 := by
  ext x; simp

private lemma mulPermZMod_mul {n : ℕ} (u v : (ZMod n)ˣ) :
    mulPermZMod (u * v) = mulPermZMod u * mulPermZMod v := by
  ext x; simp [mul_assoc]

private lemma sign_mulPermZMod_prime {p : ℕ} [Fact p.Prime] (hp : p ≠ 2) (u : (ZMod p)ˣ) :
    (Equiv.Perm.sign (mulPermZMod u) : ℤ) = legendreSym p (u : ZMod p).val := by
  have hp_odd : Odd p := (Fact.out : p.Prime).odd_of_ne_two hp
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  -- First prove for the generator g
  have hgen_sign : Equiv.Perm.sign (mulPermZMod g) = -1 := by
    have hcyc : (mulPermZMod g).IsCycle := by
      refine ⟨(1 : ZMod p), ?_, ?_⟩
      · intro h1
        have hgeq1 : g = 1 := by
          ext
          simpa using h1
        have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
          rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
        have hord : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
        rw [hgeq1, orderOf_one] at hord
        have hp3 : 3 ≤ p := by
          have := (Fact.out : p.Prime).two_le
          omega
        omega
      · intro y hy
        have hy0 : y ≠ 0 := by
          intro h0; subst h0; apply hy; simp
        let uy : (ZMod p)ˣ := Units.mk0 y hy0
        obtain ⟨k, hk⟩ := hg uy
        dsimp only at hk
        refine ⟨k, ?_⟩
        have hpow : ∀ (m : ℤ) (z : ZMod p), (mulPermZMod g ^ m) z = ((g ^ m : (ZMod p)ˣ) : ZMod p) * z := by
          intro m
          induction m using Int.induction_on with
          | zero => intro z; simp
          | succ n ih =>
            intro z
            rw [zpow_add_one, Equiv.Perm.mul_apply, ih, zpow_add_one]
            simp [mul_assoc]
          | pred n ih =>
            intro z
            have hinv : ∀ w : ZMod p, (mulPermZMod g)⁻¹ w = ((g⁻¹ : (ZMod p)ˣ) : ZMod p) * w := fun _ => rfl
            rw [zpow_sub_one, Equiv.Perm.mul_apply, hinv, ih, zpow_sub_one, Units.val_mul, mul_assoc]
        rw [hpow, hk]
        change (uy : ZMod p) * 1 = y
        rw [mul_one]; rfl
    have hsupp : (mulPermZMod g).support = Finset.univ.erase (0 : ZMod p) := by
      ext x
      simp only [Equiv.Perm.mem_support, Finset.mem_erase, Finset.mem_univ, and_true]
      constructor
      · intro hx h0; subst h0; apply hx; simp
      · intro hx0 hfix
        have h1 : (g : ZMod p) * x = 1 * x := by simpa using hfix
        have hgeq1 : g = 1 := by
          ext; exact mul_right_cancel₀ hx0 h1
        have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
          rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
        have hord : orderOf g = p - 1 := by
          rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
        rw [hgeq1, orderOf_one] at hord
        have hp3 : 3 ≤ p := by have := (Fact.out : p.Prime).two_le; omega
        omega
    rw [hcyc.sign, hsupp, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card p]
    have heven : Even (p - 1) := by rcases hp_odd with ⟨m, rfl⟩; exact ⟨m, by omega⟩
    rw [heven.neg_one_pow]
  have hgen_leg : legendreSym p (g : ZMod p).val = -1 := by
    have hg_not_sq : ¬ IsSquare ((((g : ZMod p).val : ℕ) : ℤ) : ZMod p) := by
      rw [Int.cast_natCast, ZMod.natCast_zmod_val]
      rintro ⟨r, hr⟩
      have hr0 : r ≠ 0 := by
        intro h0; subst h0; simp at hr
      let ur : (ZMod p)ˣ := Units.mk0 r hr0
      have hgu : g = ur ^ 2 := by
        ext; simpa [sq, ur] using hr
      obtain ⟨k, hk⟩ := hg ur
      dsimp only at hk
      have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
        rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
      have hord : orderOf g = p - 1 := by
        rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
      have hpow1 : g ^ (2 * k - 1) = 1 := by
        rw [zpow_sub_one, mul_comm 2 k, zpow_mul, hk]
        have h2 : ur ^ (2 : ℤ) = ur ^ (2 : ℕ) := rfl
        rw [h2, ← hgu, mul_inv_cancel]
      have hdvd : (orderOf g : ℤ) ∣ (2 * k - 1) := orderOf_dvd_iff_zpow_eq_one.mpr hpow1
      rw [hord] at hdvd
      have heven : (2 : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
        rcases hp_odd with ⟨m, hm⟩
        refine ⟨m, ?_⟩; omega
      have h2dvd : (2 : ℤ) ∣ (2 * k - 1) := dvd_trans heven hdvd
      omega
    exact (legendreSym.eq_neg_one_iff p).mpr hg_not_sq
  -- Express u = g^k and use multiplicativity
  obtain ⟨k, hk⟩ := hg u
  have hsign_u : (Equiv.Perm.sign (mulPermZMod u) : ℤ) = (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) := by
    have hhom : ∀ m : ℤ, Equiv.Perm.sign (mulPermZMod (g ^ m)) = (Equiv.Perm.sign (mulPermZMod g)) ^ m := by
      intro m
      induction m using Int.induction_on with
      | zero => simp [mulPermZMod_one]
      | succ n ih => rw [zpow_add_one, mulPermZMod_mul, map_mul, ih, zpow_add_one]
      | pred n ih =>
        rw [zpow_sub_one, mulPermZMod_mul, map_mul, ih, zpow_sub_one]
        congr 1
        have h1 : mulPermZMod g * mulPermZMod g⁻¹ = 1 := by
          rw [← mulPermZMod_mul, mul_inv_cancel, mulPermZMod_one]
        have h2 := congr_arg Equiv.Perm.sign h1
        rw [map_mul, map_one] at h2
        exact eq_inv_of_mul_eq_one_right h2
    rw [← hk, hhom, hgen_sign]
  have hleg_u : legendreSym p (u : ZMod p).val = (((-1 : ℤˣ) ^ k : ℤˣ) : ℤ) := by
    have hpow_leg : ∀ m : ℕ, legendreSym p ((g ^ m : (ZMod p)ˣ) : ZMod p).val = (-1 : ℤ) ^ m := by
      intro m
      induction m with
      | zero =>
        have hp1 : 1 < p := (Fact.out : p.Prime).one_lt
        have : NeZero p := ⟨(Fact.out : p.Prime).ne_zero⟩
        simp [ZMod.val_one]
      | succ n ih =>
        have heq : (((((g ^ (n + 1) : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℤ) : ZMod p) =
            (((((g ^ n : (ZMod p)ˣ) : ZMod p).val : ℕ) : ℤ) * ((((g : ZMod p).val : ℕ) : ℤ)) : ZMod p) := by
          simp [pow_succ]
        have hleg_eq := congr_arg (legendreSym p) (show ((((g ^ (n + 1) : (ZMod p)ˣ) : ZMod p).val : ℤ)) % (p : ℤ) =
            ((((g ^ n : (ZMod p)ˣ) : ZMod p).val : ℤ) * ((g : ZMod p).val : ℤ)) % (p : ℤ) by
          rw [← Int.ModEq, ← ZMod.intCast_eq_intCast_iff]
          simpa using heq)
        rw [← legendreSym.mod p, ← legendreSym.mod p] at hleg_eq
        rw [hleg_eq, legendreSym.mul, ih, hgen_leg, pow_succ]
    -- Use k % (p - 1) to reduce to ℕ
    have hcard : Fintype.card (ZMod p)ˣ = p - 1 := by
      rw [ZMod.card_units_eq_totient, Nat.totient_prime Fact.out]
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, hcard]
    have hp1 : 0 < p - 1 := by have := (Fact.out : p.Prime).two_le; omega
    let r : ℕ := (k % ((p - 1 : ℕ) : ℤ)).toNat
    have hr_eq : (r : ℤ) = k % ((p - 1 : ℕ) : ℤ) :=
      Int.toNat_of_nonneg (Int.emod_nonneg k (by omega))
    have hgr : g ^ (r : ℤ) = u := by
      rw [← hk, hr_eq]
      have hdiv : g ^ (k - k % ((p - 1 : ℕ) : ℤ)) = 1 := by
        rw [← orderOf_dvd_iff_zpow_eq_one, hord]
        exact ⟨k / ((p - 1 : ℕ) : ℤ), by have := Int.mul_ediv_add_emod k ((p - 1 : ℕ) : ℤ); linarith⟩
      rw [zpow_sub] at hdiv
      exact (eq_of_div_eq_one hdiv).symm
    have hgr' : g ^ r = u := by simpa using hgr
    rw [← hgr', hpow_leg r]
    have hpar : (2 : ℤ) ∣ (k - (r : ℤ)) := by
      have hd : ((p - 1 : ℕ) : ℤ) ∣ (k - (r : ℤ)) := by
        rw [hr_eq]
        exact ⟨k / ((p - 1 : ℕ) : ℤ), by have := Int.mul_ediv_add_emod k ((p - 1 : ℕ) : ℤ); linarith⟩
      have heven : (2 : ℤ) ∣ ((p - 1 : ℕ) : ℤ) := by
        rcases hp_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
      exact dvd_trans heven hd
    obtain ⟨t, ht⟩ := hpar
    have hkeq : k = (r : ℤ) + 2 * t := by omega
    rw [hkeq, zpow_add, zpow_mul, zpow_two]
    simp
  rw [hsign_u, hleg_u]

private lemma sign_add_odd {m : ℕ} [NeZero m] (hm : Odd m) (d : ZMod m) :
    Equiv.Perm.sign (Equiv.addRight d) = 1 := by
  have h1 : Equiv.Perm.sign (Equiv.addRight (1 : ZMod m)) = 1 := by
    rcases eq_or_ne m 1 with rfl | hm1
    · have : Equiv.addRight (1 : ZMod 1) = 1 := by ext x; exact Subsingleton.elim _ _
      rw [this, map_one]
    · have h1ne0 : (1 : ZMod m) ≠ 0 := by
        intro h
        have := congr_arg ZMod.val h
        rw [ZMod.val_zero, ZMod.val_one'' hm1] at this
        omega
      have hcyc : (Equiv.addRight (1 : ZMod m)).IsCycle := by
        refine ⟨0, ?_, ?_⟩
        · simp [h1ne0]
        · intro y _
          refine ⟨y.val, ?_⟩
          have hpow : ∀ k : ℕ, (Equiv.addRight (1 : ZMod m) ^ k) 0 = (k : ZMod m) := by
            intro k
            induction k with
            | zero => simp
            | succ n ih =>
              rw [pow_succ', Equiv.Perm.mul_apply, ih]
              simp
          rw [zpow_natCast, hpow, ZMod.natCast_zmod_val]
      have hsupp : (Equiv.addRight (1 : ZMod m)).support = Finset.univ := by
        ext x
        simp [h1ne0]
      rw [hcyc.sign, hsupp, Finset.card_univ, ZMod.card m, hm.neg_one_pow]
      simp
  have hd_eq : Equiv.addRight d = Equiv.addRight (1 : ZMod m) ^ d.val := by
    have hpow : ∀ k : ℕ, Equiv.addRight (1 : ZMod m) ^ k = Equiv.addRight (k : ZMod m) := by
      intro k
      induction k with
      | zero => ext x; simp
      | succ n ih =>
        ext x
        rw [pow_succ', Equiv.Perm.mul_apply, ih]
        simp [add_assoc]
    rw [hpow, ZMod.natCast_zmod_val]
  rw [hd_eq, map_pow, h1, one_pow]

private def fiberPerm {α β : Type*} (f : β → Equiv.Perm α) : Equiv.Perm (α × β) where
  toFun p := (f p.2 p.1, p.2)
  invFun p := ((f p.2).symm p.1, p.2)
  left_inv p := by simp
  right_inv p := by simp

private lemma sign_fiber_perm {α β : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
    (f : β → Equiv.Perm α) :
    Equiv.Perm.sign (fiberPerm f) = ∏ b : β, Equiv.Perm.sign (f b) := by
  let single : β → Equiv.Perm α → Equiv.Perm (α × β) := fun b₀ σ =>
    fiberPerm (Function.update (fun _ => 1) b₀ σ)
  have hsingle_sign : ∀ (b₀ : β) (σ : Equiv.Perm α), Equiv.Perm.sign (single b₀ σ) = Equiv.Perm.sign σ := by
    intro b₀ σ
    let emb : α ↪ α × β := ⟨fun a => (a, b₀), fun a₁ a₂ h => (Prod.mk.inj h).1⟩
    have hcomp : single b₀ σ = σ.extendDomain (Equiv.ofInjective emb emb.injective) := by
      apply Equiv.ext
      rintro ⟨a, b⟩
      by_cases hb : b = b₀
      · subst hb
        have h2 := Equiv.Perm.extendDomain_apply_image σ (Equiv.ofInjective emb emb.injective) a
        change (single b σ) (a, b) = (σ.extendDomain (Equiv.ofInjective emb emb.injective)) (a, b)
        have h1 : (Equiv.ofInjective emb emb.injective a : α × β) = (a, b) := rfl
        rw [← h1, h2]
        change (Function.update (fun _ => (1 : Equiv.Perm α)) b σ b a, b) = (σ a, b)
        simp
      · have hnot : (a, b) ∉ Set.range emb := by
          rintro ⟨a', ha'⟩; exact hb (Prod.mk.inj ha').2.symm
        change (single b₀ σ) (a, b) = (σ.extendDomain (Equiv.ofInjective emb emb.injective)) (a, b)
        rw [Equiv.Perm.extendDomain_apply_not_subtype σ (Equiv.ofInjective emb emb.injective) hnot]
        change (Function.update (fun _ => (1 : Equiv.Perm α)) b₀ σ b a, b) = (a, b)
        simp [hb]
    rw [hcomp, Equiv.Perm.sign_extendDomain]
  have hprod : ∀ s : Finset β, Equiv.Perm.sign (fiberPerm (fun b => if b ∈ s then f b else 1)) =
      ∏ b ∈ s, Equiv.Perm.sign (f b) := by
    intro s
    induction s using Finset.induction_on with
    | empty =>
      have h1 : fiberPerm (fun _ : β => (1 : Equiv.Perm α)) = 1 := by
        apply Equiv.ext; rintro ⟨a, b⟩; rfl
      simp [h1]
    | @insert b₀ s hb₀ ih =>
      have hmul : fiberPerm (fun b => if b ∈ insert b₀ s then f b else 1) =
          single b₀ (f b₀) * fiberPerm (fun b => if b ∈ s then f b else 1) := by
        apply Equiv.ext
        rintro ⟨a, b⟩
        change ((if b ∈ insert b₀ s then f b else 1) a, b) =
          (Function.update (fun _ => (1 : Equiv.Perm α)) b₀ (f b₀) b ((if b ∈ s then f b else 1) a), b)
        by_cases hb : b = b₀
        · subst hb; simp [hb₀]
        · simp [hb]
      rw [hmul, map_mul, hsingle_sign, ih, Finset.prod_insert hb₀]
  have huniv := hprod Finset.univ
  simpa using huniv

private lemma sign_mulPermZMod_mul_odd {m n : ℕ} [NeZero m] [NeZero n] [NeZero (m * n)]
    (hm : Odd m) (hn : Odd n) (a : ℤ)
    (uMN : (ZMod (m * n))ˣ) (uM : (ZMod m)ˣ) (uN : (ZMod n)ˣ)
    (huMN : (uMN : ZMod (m * n)) = (a : ZMod (m * n)))
    (huM : (uM : ZMod m) = (a : ZMod m))
    (huN : (uN : ZMod n) = (a : ZMod n)) :
    Equiv.Perm.sign (mulPermZMod uMN) =
      Equiv.Perm.sign (mulPermZMod uM) * Equiv.Perm.sign (mulPermZMod uN) := by
  have hpos_m : 0 < m := Nat.pos_of_ne_zero (NeZero.ne m)
  have hpos_n : 0 < n := Nat.pos_of_ne_zero (NeZero.ne n)
  -- Explicit bijection e : ZMod m × ZMod n ≃ ZMod (m * n) given by (q, r) ↦ n * q.val + r.val
  let e : ZMod m × ZMod n ≃ ZMod (m * n) :=
    { toFun := fun p => ((n * p.1.val + p.2.val : ℕ) : ZMod (m * n))
      invFun := fun x => ((x.val / n : ℕ), (x.val % n : ℕ))
      left_inv := fun ⟨q, r⟩ => by
        have hlt : n * q.val + r.val < m * n := by
          have hq := ZMod.val_lt q; have hr := ZMod.val_lt r; nlinarith
        have hv : (((n * q.val + r.val : ℕ) : ZMod (m * n))).val = n * q.val + r.val :=
          ZMod.val_natCast_of_lt hlt
        apply Prod.ext
        · change (((((n * q.val + r.val : ℕ) : ZMod (m * n))).val / n : ℕ) : ZMod m) = q
          rw [hv, Nat.mul_add_div hpos_n, Nat.div_eq_of_lt (ZMod.val_lt r), add_zero, ZMod.natCast_zmod_val]
        · change (((((n * q.val + r.val : ℕ) : ZMod (m * n))).val % n : ℕ) : ZMod n) = r
          rw [hv, Nat.mul_add_mod, Nat.mod_eq_of_lt (ZMod.val_lt r), ZMod.natCast_zmod_val]
      right_inv := fun x => by
        have hq_lt : x.val / n < m := by
          have hx := ZMod.val_lt x
          exact Nat.div_lt_of_lt_mul (by linarith)
        have hr_lt : x.val % n < n := Nat.mod_lt _ hpos_n
        change ((n * (((x.val / n : ℕ) : ZMod m).val) + (((x.val % n : ℕ) : ZMod n).val) : ℕ) : ZMod (m * n)) = x
        rw [ZMod.val_natCast_of_lt hq_lt, ZMod.val_natCast_of_lt hr_lt, Nat.div_add_mod, ZMod.natCast_zmod_val] }
  -- Express e.symm.permCongr (mulPermZMod uMN) as a skew product on ZMod m × ZMod n
  let a0 : ℕ := (a % ((m * n : ℕ) : ℤ)).toNat
  have ha0_eq : (a0 : ℤ) = a % ((m * n : ℕ) : ℤ) := by
    have hpos : (0 : ℤ) < (m * n : ℕ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne (m * n))
    exact Int.toNat_of_nonneg (Int.emod_nonneg a (ne_of_gt hpos))
  have ha0_MN : (a0 : ZMod (m * n)) = (uMN : ZMod (m * n)) := by
    rw [huMN, ← Int.cast_natCast, ha0_eq, ZMod.intCast_mod]
  have ha0_M : (a0 : ZMod m) = (uM : ZMod m) := by
    rw [huM, ← Int.cast_natCast, ha0_eq]
    have hdiv : ((m : ℤ)) ∣ ((m * n : ℕ) : ℤ) := by push_cast; exact dvd_mul_right _ _
    have hmod : a % ((m * n : ℕ) : ℤ) ≡ a [ZMOD m] :=
      Int.ModEq.of_dvd hdiv (Int.mod_modEq a _)
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
  have ha0_N : (a0 : ZMod n) = (uN : ZMod n) := by
    rw [huN, ← Int.cast_natCast, ha0_eq]
    have hdiv : ((n : ℤ)) ∣ ((m * n : ℕ) : ℤ) := by push_cast; exact dvd_mul_left _ _
    have hmod : a % ((m * n : ℕ) : ℤ) ≡ a [ZMOD n] :=
      Int.ModEq.of_dvd hdiv (Int.mod_modEq a _)
    exact (ZMod.intCast_eq_intCast_iff _ _ _).mpr hmod
  -- Define the two factor permutations on ZMod m × ZMod n
  let c : ZMod n → ZMod m := fun r => ((a0 * ((mulPermZMod uN).symm r).val / n : ℕ) : ZMod m)
  let σ_fib : Equiv.Perm (ZMod m × ZMod n) :=
    fiberPerm (fun r : ZMod n => Equiv.addRight (c r) * mulPermZMod uM)
  let σ_base : Equiv.Perm (ZMod m × ZMod n) :=
    (Equiv.refl (ZMod m)).prodCongr (mulPermZMod uN)
  have hconj : e.symm.permCongr (mulPermZMod uMN) = σ_fib * σ_base := by
    apply Equiv.ext
    rintro ⟨q, r⟩
    have hlt_e : n * q.val + r.val < m * n := by
      have hq := ZMod.val_lt q; have hr := ZMod.val_lt r; nlinarith
    have hval_e : (e (q, r)).val = n * q.val + r.val := ZMod.val_natCast_of_lt hlt_e
    have hval_prod : (mulPermZMod uMN (e (q, r))).val = (a0 * (n * q.val + r.val)) % (m * n) := by
      rw [mulPermZMod_apply, ← ha0_MN, ZMod.val_mul, ZMod.val_natCast, hval_e, Nat.mod_mul_mod]
    have hdiv_eq : ((a0 * (n * q.val + r.val)) % (m * n)) / n =
        (a0 * q.val + a0 * r.val / n) % m := by
      have h1 : a0 * (n * q.val + r.val) = n * (a0 * q.val + a0 * r.val / n) + (a0 * r.val % n) := by
        have := Nat.div_add_mod (a0 * r.val) n
        linarith
      rw [h1, show m * n = n * m by ring]
      have hlt : a0 * r.val % n < n := Nat.mod_lt _ hpos_n
      have h2 : (n * (a0 * q.val + a0 * r.val / n) + a0 * r.val % n) % (n * m) =
          n * ((a0 * q.val + a0 * r.val / n) % m) + a0 * r.val % n := by
        have hq_mod := Nat.div_add_mod (a0 * q.val + a0 * r.val / n) m
        set Q := a0 * q.val + a0 * r.val / n
        calc (n * Q + a0 * r.val % n) % (n * m)
            = (n * (m * (Q / m) + Q % m) + a0 * r.val % n) % (n * m) := by rw [hq_mod]
          _ = (n * m * (Q / m) + (n * (Q % m) + a0 * r.val % n)) % (n * m) := by ring_nf
          _ = (n * (Q % m) + a0 * r.val % n) % (n * m) := Nat.mul_add_mod _ _ _
          _ = n * (Q % m) + a0 * r.val % n := by
              apply Nat.mod_eq_of_lt
              have := Nat.mod_lt Q hpos_m
              nlinarith
      rw [h2, Nat.mul_add_div hpos_n, Nat.div_eq_of_lt hlt, add_zero]
    have hsymm_r : (mulPermZMod uN).symm (mulPermZMod uN r) = r := Equiv.symm_apply_apply _ _
    apply Prod.ext
    · change ((((mulPermZMod uMN (e (q, r))).val / n : ℕ) : ZMod m)) =
        (uM : ZMod m) * q + c (mulPermZMod uN r)
      rw [hval_prod, hdiv_eq, ← ha0_M, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul,
        ZMod.natCast_zmod_val]
      dsimp only [c]
      rw [hsymm_r]
    · change ((((mulPermZMod uMN (e (q, r))).val % n : ℕ) : ZMod n)) = (uN : ZMod n) * r
      rw [hval_prod, Nat.mod_mod_of_dvd _ (dvd_mul_left n m), ← ha0_N, ZMod.natCast_mod]
      push_cast
      rw [ZMod.natCast_zmod_val, ZMod.natCast_self]
      ring
  have hsign_eq : Equiv.Perm.sign (mulPermZMod uMN) =
      Equiv.Perm.sign σ_fib * Equiv.Perm.sign σ_base := by
    have h1 := Equiv.Perm.sign_permCongr e.symm (mulPermZMod uMN)
    rw [← map_mul, ← hconj, h1]
  have hsign_fib : Equiv.Perm.sign σ_fib = Equiv.Perm.sign (mulPermZMod uM) := by
    rw [show σ_fib = fiberPerm (fun r : ZMod n => Equiv.addRight (c r) * mulPermZMod uM) from rfl,
      sign_fiber_perm]
    have hconst : ∀ r : ZMod n, Equiv.Perm.sign (Equiv.addRight (c r) * mulPermZMod uM) =
        Equiv.Perm.sign (mulPermZMod uM) := by
      intro r
      rw [map_mul, sign_add_odd hm (c r), one_mul]
    simp_rw [hconst]
    rw [Finset.prod_const, Finset.card_univ, ZMod.card n]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (mulPermZMod uM)) with h | h <;> rw [h]
    · simp
    · exact Odd.neg_one_pow hn
  have hsign_base : Equiv.Perm.sign σ_base = Equiv.Perm.sign (mulPermZMod uN) := by
    let sw : ZMod m × ZMod n ≃ ZMod n × ZMod m := Equiv.prodComm _ _
    have hsw : sw.permCongr σ_base = fiberPerm (fun _ : ZMod m => mulPermZMod uN) := by
      apply Equiv.ext; rintro ⟨r, q⟩; rfl
    have h1 := Equiv.Perm.sign_permCongr sw σ_base
    rw [← h1, hsw, sign_fiber_perm (fun _ : ZMod m => mulPermZMod uN),
      Finset.prod_const, Finset.card_univ, ZMod.card m]
    rcases Int.units_eq_one_or (Equiv.Perm.sign (mulPermZMod uN)) with h | h <;> rw [h]
    · simp
    · exact Odd.neg_one_pow hm
  rw [hsign_eq, hsign_fib, hsign_base]

private lemma zolotarev_odd (a : ℤ) :
    ∀ (n : ℕ) [NeZero n], Odd n → ∀ (u : (ZMod n)ˣ), (u : ZMod n) = (a : ZMod n) →
      (Equiv.Perm.sign (mulPermZMod u) : ℤ) = jacobiSym a n := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro hne hn u hu
    rcases eq_or_ne n 1 with rfl | hn1
    · have h1 : mulPermZMod u = 1 := by ext x; exact Subsingleton.elim _ _
      rw [h1, map_one, Units.val_one, jacobiSym.one_right]
    · let p := n.minFac
      have hp : p.Prime := Nat.minFac_prime hn1
      have hpdvd : p ∣ n := Nat.minFac_dvd n
      obtain ⟨m, hm_eq⟩ := hpdvd
      have hp_odd : Odd p := by
        rcases hp.eq_two_or_odd with h2 | hodd
        · exfalso
          have h2dvd : 2 ∣ n := by rw [← h2]; exact Nat.minFac_dvd n
          rcases hn with ⟨k, rfl⟩
          omega
        · exact Nat.odd_iff.mpr hodd
      have hm_odd : Odd m := by
        rcases Nat.even_or_odd m with ⟨k, rfl⟩ | hm_odd
        · exfalso
          have h2 : n = 2 * (p * k) := by rw [hm_eq]; ring
          rcases hn with ⟨l, hl⟩; omega
        · exact hm_odd
      have hm_lt : m < n := by
        have h2 : 2 ≤ p := hp.two_le
        have hm_pos : 0 < m := by rcases hm_odd with ⟨k, rfl⟩; omega
        nlinarith
      have : NeZero p := ⟨hp.ne_zero⟩
      have : NeZero m := ⟨by rcases hm_odd with ⟨k, rfl⟩; omega⟩
      have : NeZero (p * m) := ⟨by rw [← hm_eq]; exact hne.out⟩
      let ePM : ZMod n ≃+* ZMod (p * m) := ZMod.ringEquivCongr hm_eq
      let uPM : (ZMod (p * m))ˣ := Units.map ePM.toRingHom.toMonoidHom u
      have huPM : (uPM : ZMod (p * m)) = (a : ZMod (p * m)) := by
        change ePM (u : ZMod n) = (a : ZMod (p * m))
        rw [hu, map_intCast]
      let uP : (ZMod p)ˣ := Units.map (ZMod.castHom (dvd_mul_right p m) (ZMod p)).toMonoidHom uPM
      let uM : (ZMod m)ˣ := Units.map (ZMod.castHom (dvd_mul_left m p) (ZMod m)).toMonoidHom uPM
      have huP : (uP : ZMod p) = (a : ZMod p) := by
        change ZMod.castHom (dvd_mul_right p m) (ZMod p) (uPM : ZMod (p * m)) = (a : ZMod p)
        rw [huPM, map_intCast]
      have huM : (uM : ZMod m) = (a : ZMod m) := by
        change ZMod.castHom (dvd_mul_left m p) (ZMod m) (uPM : ZMod (p * m)) = (a : ZMod m)
        rw [huPM, map_intCast]
      have hconj : ePM.toEquiv.symm.permCongr (mulPermZMod uPM) = mulPermZMod u := by
        ext x
        simp only [Equiv.permCongr_apply, Equiv.symm_symm, mulPermZMod_apply]
        change ePM.symm (ePM (u : ZMod n) * ePM x) = (u : ZMod n) * x
        rw [← map_mul, RingEquiv.symm_apply_apply]
      have hsign_eq : Equiv.Perm.sign (mulPermZMod u) = Equiv.Perm.sign (mulPermZMod uPM) := by
        rw [← hconj]
        exact Equiv.Perm.sign_permCongr ePM.toEquiv.symm (mulPermZMod uPM)
      have hmul := sign_mulPermZMod_mul_odd hp_odd hm_odd a uPM uP uM huPM huP huM
      have hih := ih m hm_lt hm_odd uM huM
      have : Fact p.Prime := ⟨hp⟩
      have hp_ne2 : p ≠ 2 := by intro h2; rw [h2] at hp_odd; exact absurd hp_odd (by decide)
      have hprime := sign_mulPermZMod_prime hp_ne2 uP
      have hleg_eq : legendreSym p (uP : ZMod p).val = jacobiSym a p := by
        simp only [jacobiSym, Nat.primeFactorsList_prime hp, List.pmap_cons, List.pmap_nil,
          List.prod_cons, List.prod_nil, mul_one]
        have hmod : (((uP : ZMod p).val : ℕ) : ℤ) % (p : ℤ) = a % (p : ℤ) := by
          rw [← Int.ModEq, ← ZMod.intCast_eq_intCast_iff, Int.cast_natCast, ZMod.natCast_zmod_val, huP]
        have h1 := congr_arg (legendreSym p) hmod
        rwa [← legendreSym.mod p, ← legendreSym.mod p] at h1
      rw [hsign_eq, hmul, Units.val_mul, hprime, hleg_eq, hih, hm_eq, jacobiSym.mul_right]

-- ============================================================================
-- Section 2: Matrix Determinant Lemma & Toeplitz-like matrix T
-- ============================================================================

private lemma det_one_sub_vecMulVec_ones {n : ℕ} (w : Fin n → ℝ) :
    (1 - Matrix.vecMulVec w (fun _ => (1 : ℝ))).det = 1 - ∑ i : Fin n, w i := by
  let A1 : Matrix (Fin 1) (Fin 1) ℝ := 1
  let B1 : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ _ => (1 : ℝ)
  let C1 : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => w i
  let D1 : Matrix (Fin n) (Fin n) ℝ := 1
  let _ : Invertible A1 := invertibleOne
  let _ : Invertible D1 := invertibleOne
  have h1 := Matrix.det_fromBlocks₁₁ A1 B1 C1 D1
  have h2 := Matrix.det_fromBlocks₂₂ A1 B1 C1 D1
  have heq : D1 - C1 * ⅟A1 * B1 = 1 - Matrix.vecMulVec w (fun _ => (1 : ℝ)) := by
    ext i j
    simp [A1, B1, C1, D1, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have heq2 : A1 - B1 * ⅟D1 * C1 = Matrix.of fun _ _ => 1 - ∑ i : Fin n, w i := by
    ext i j
    have hij : i = j := Subsingleton.elim i j
    subst hij
    simp [A1, B1, C1, D1, Matrix.mul_apply]
  rw [heq, show A1.det = 1 from Matrix.det_one, one_mul] at h1
  rw [heq2, show D1.det = 1 from Matrix.det_one, one_mul, Matrix.det_fin_one] at h2
  exact h1.symm.trans h2

private noncomputable def Tmat (n : ℕ) (q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s => if s ≤ r then 1 else q⁻¹

private lemma det_Tmat {n : ℕ} (hn : 1 ≤ n) (q : ℝ) :
    (Tmat n q).det = (1 - q⁻¹) ^ (n - 1) := by
  let L : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.of fun i j => if i = j then 1 else if i.val = j.val + 1 then -1 else 0
  have hL_tri : L.IsLowerTriangular := by
    intro i j hij
    simp only [L, Matrix.of_apply]
    have hlt : i.val < j.val := hij
    have h1 : i ≠ j := by intro h; subst h; omega
    have h2 : i.val ≠ j.val + 1 := by omega
    simp [h1, h2]
  have hL_det : L.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular L hL_tri]
    exact Finset.prod_eq_one fun i _ => by simp [L]
  have hLT : ∀ i j : Fin n, (L * Tmat n q) i j =
      if i.val = 0 then (if j.val = 0 then 1 else q⁻¹)
      else if i = j then 1 - q⁻¹ else 0 := by
    intro i j
    rw [Matrix.mul_apply]
    by_cases hi0 : i.val = 0
    · have hsum : (∑ k : Fin n, L i k * Tmat n q k j) = L i i * Tmat n q i j := by
        refine Finset.sum_eq_single i (fun k _ hki => ?_) (fun h => absurd (Finset.mem_univ i) h)
        have h2 : i.val ≠ k.val + 1 := by omega
        simp [L, hki.symm, h2]
      rw [hsum]
      simp only [L, Tmat, Matrix.of_apply, ↓reduceIte, one_mul, hi0]
      by_cases hj0 : j.val = 0
      · have hle : j ≤ i := by exact Fin.le_def.mpr (by omega)
        simp [hj0, hle]
      · have hnotle : ¬ j ≤ i := by intro h; have := Fin.le_def.mp h; omega
        simp [hj0, hnotle]
    · let iPrev : Fin n := ⟨i.val - 1, by omega⟩
      have hne_prev : iPrev ≠ i := by intro h; have := congr_arg Fin.val h; dsimp only [iPrev] at this; omega
      have hsum : (∑ k : Fin n, L i k * Tmat n q k j) =
          L i i * Tmat n q i j + L i iPrev * Tmat n q iPrev j := by
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
        congr 1
        refine Finset.sum_eq_single iPrev (fun k hk hkp => ?_) (fun h => absurd (Finset.mem_erase.mpr ⟨hne_prev, Finset.mem_univ _⟩) h)
        have hki : i ≠ k := (Finset.mem_erase.mp hk).1.symm
        have h2 : i.val ≠ k.val + 1 := by
          intro heq; apply hkp; exact Fin.ext (by dsimp only [iPrev]; omega)
        simp [L, hki, h2]
      rw [hsum]
      have hLi : L i i = 1 := by simp [L]
      have hLp : L i iPrev = -1 := by
        have h2 : i.val = iPrev.val + 1 := by dsimp only [iPrev]; omega
        simp [L, hne_prev.symm, h2]
      rw [hLi, hLp, one_mul, neg_one_mul]
      simp only [hi0, ↓reduceIte, Tmat, Matrix.of_apply]
      by_cases hij : i = j
      · subst hij
        have hnot : ¬ i ≤ iPrev := by intro h; have := Fin.le_def.mp h; dsimp only [iPrev] at this; omega
        simp [hnot]; ring
      · simp only [hij, ↓reduceIte]
        by_cases hji : j ≤ i
        · have hjlt : j.val < i.val := lt_of_le_of_ne (Fin.le_def.mp hji) (fun h => hij (Fin.ext h.symm))
          have hjp : j ≤ iPrev := Fin.le_def.mpr (by dsimp only [iPrev]; omega)
          simp [hji, hjp]
        · have hnot : ¬ j ≤ iPrev := by
            intro h; apply hji; exact Fin.le_def.mpr (le_trans (Fin.le_def.mp h) (by dsimp only [iPrev]; omega))
          simp [hji, hnot]
  have hLT_tri : (L * Tmat n q).BlockTriangular id := by
    intro i j hij
    rw [hLT]
    have hgt : j.val < i.val := hij
    have hi0 : i.val ≠ 0 := by omega
    have hne : i ≠ j := by intro h; subst h; omega
    simp [hi0, hne]
  have hdet_LT : (L * Tmat n q).det = (1 - q⁻¹) ^ (n - 1) := by
    rw [Matrix.det_of_isUpperTriangular hLT_tri]
    let i0 : Fin n := ⟨0, by omega⟩
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i0)]
    have h0 : (L * Tmat n q) i0 i0 = 1 := by rw [hLT]; simp [i0]
    rw [h0, one_mul]
    have hrest : ∀ i ∈ Finset.univ.erase i0, (L * Tmat n q) i i = 1 - q⁻¹ := by
      intro i hi
      have hne : i ≠ i0 := (Finset.mem_erase.mp hi).1
      have hi0 : i.val ≠ 0 := fun h => hne (Fin.ext h)
      rw [hLT]; simp [hi0]
    rw [Finset.prod_congr rfl hrest, Finset.prod_const, Finset.card_erase_of_mem (Finset.mem_univ i0),
      Finset.card_univ, Fintype.card_fin]
  rw [← hdet_LT, Matrix.det_mul, hL_det, one_mul]

private noncomputable def Tinv (n : ℕ) (q : ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun r s =>
    if r = s then (1 - q⁻¹)⁻¹
    else if s.val + 1 = r.val then -(1 - q⁻¹)⁻¹
    else if r.val = 0 ∧ s.val + 1 = n then -(q⁻¹ * (1 - q⁻¹)⁻¹)
    else 0

private lemma Tmat_mul_Tinv {n : ℕ} (hn : 2 ≤ n) {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    Tmat n q * Tinv n q = 1 := by
  have h1q : 1 - q⁻¹ ≠ 0 := by
    intro h; apply hq1
    have : q⁻¹ = 1 := by linarith
    exact inv_eq_one.mp this
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  by_cases hjlast : j.val + 1 = n
  · -- Last column j = n - 1: Tinv k j is nonzero at k = 0 and k = j
    let k0 : Fin n := ⟨0, by omega⟩
    have hk0j : k0 ≠ j := by intro h; have := congr_arg Fin.val h; dsimp only [k0] at this; omega
    have hsum : (∑ k : Fin n, Tmat n q i k * Tinv n q k j) =
        Tmat n q i j * Tinv n q j j + Tmat n q i k0 * Tinv n q k0 j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      refine Finset.sum_eq_single k0 (fun k hk hkk0 => ?_)
        (fun h => absurd (Finset.mem_erase.mpr ⟨hk0j, Finset.mem_univ _⟩) h)
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have h2 : j.val + 1 ≠ k.val := by omega
      have h3 : k.val ≠ 0 := fun h => hkk0 (Fin.ext h)
      simp [Tinv, hkj, h2, h3]
    rw [hsum]
    have hTjj : Tinv n q j j = (1 - q⁻¹)⁻¹ := by simp [Tinv]
    have hTk0j : Tinv n q k0 j = -(q⁻¹ * (1 - q⁻¹)⁻¹) := by
      have hn0 : n ≠ 0 := by omega
      simp [Tinv, hk0j, hjlast, k0, hn0]
    have hTik0 : Tmat n q i k0 = 1 := by
      simp only [Tmat, Matrix.of_apply, Fin.le_def, k0, Nat.zero_le, ↓reduceIte]
    rw [hTjj, hTk0j, hTik0]
    by_cases hij : i = j
    · subst hij
      have hTii : Tmat n q i i = 1 := by simp [Tmat]
      rw [hTii, if_pos rfl]
      field_simp [h1q]; ring
    · have hnotle : ¬ j ≤ i := by
        intro h; apply hij; exact Fin.ext (by have := Fin.le_def.mp h; omega)
      have hTij : Tmat n q i j = q⁻¹ := by simp [Tmat, hnotle]
      rw [hTij, if_neg hij]
      ring
  · -- Non-last column j < n - 1: Tinv k j is nonzero at k = j and k = j + 1
    let jNext : Fin n := ⟨j.val + 1, by omega⟩
    have hjNext : jNext ≠ j := by intro h; have := congr_arg Fin.val h; dsimp only [jNext] at this; omega
    have hsum : (∑ k : Fin n, Tmat n q i k * Tinv n q k j) =
        Tmat n q i j * Tinv n q j j + Tmat n q i jNext * Tinv n q jNext j := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      congr 1
      refine Finset.sum_eq_single jNext (fun k hk hkn => ?_)
        (fun h => absurd (Finset.mem_erase.mpr ⟨hjNext, Finset.mem_univ _⟩) h)
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have h2 : j.val + 1 ≠ k.val := fun h => hkn (Fin.ext (by dsimp only [jNext]; omega))
      simp [Tinv, hkj, h2, hjlast]
    rw [hsum]
    have hTjj : Tinv n q j j = (1 - q⁻¹)⁻¹ := by simp [Tinv]
    have hTjNj : Tinv n q jNext j = -(1 - q⁻¹)⁻¹ := by
      have h2 : j.val + 1 = jNext.val := rfl
      simp [Tinv, hjNext, h2]
    rw [hTjj, hTjNj]
    by_cases hij : i = j
    · subst hij
      have hTii : Tmat n q i i = 1 := by simp [Tmat]
      have hnot : ¬ jNext ≤ i := by intro h; have := Fin.le_def.mp h; dsimp only [jNext] at this; omega
      have hTin : Tmat n q i jNext = q⁻¹ := by simp [Tmat, hnot]
      rw [hTii, hTin, if_pos rfl]
      field_simp [h1q]; ring
    · rw [if_neg hij]
      by_cases hji : j ≤ i
      · have hjlt : j.val < i.val := lt_of_le_of_ne (Fin.le_def.mp hji) (fun h => hij (Fin.ext h.symm))
        have hjni : jNext ≤ i := Fin.le_def.mpr (by dsimp only [jNext]; omega)
        simp [Tmat, hji, hjni]
      · have hnot : ¬ jNext ≤ i := by
          intro h; apply hji; exact Fin.le_def.mpr (le_trans (by dsimp only [jNext]; omega) (Fin.le_def.mp h))
        simp [Tmat, hji, hnot]

-- ============================================================================
-- Section 3: Part 1 (floor matrix) and Part 2 (ceiling matrix)
-- ============================================================================

private lemma det_floor_zero_of_not_coprime_left {a : ℤ} {n : ℕ} (hn : Odd n)
    (hnot : ¬ IsCoprime a (n : ℤ)) {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (Matrix.of fun j k : Fin n =>
      qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)).det = 0 := by
  let d : ℕ := Int.gcd a (n : ℤ)
  have hd_dvd_n : d ∣ n := by
    have := Int.gcd_dvd_right a (n : ℤ)
    exact_mod_cast this
  have hd_dvd_a : (d : ℤ) ∣ a := Int.gcd_dvd_left a (n : ℤ)
  have hd_ne1 : d ≠ 1 := fun h => hnot (Int.isCoprime_iff_gcd_eq_one.mpr h)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by rcases hn with ⟨k, rfl⟩; omega)
  have hd_ge3 : 3 ≤ d := by
    have hd_odd : Odd d := by
      rcases Nat.even_or_odd d with ⟨k, hk⟩ | hodd
      · exfalso; obtain ⟨m, hm⟩ := hd_dvd_n
        have h2 : n = 2 * (k * m) := by rw [hm, hk]; ring
        rcases hn with ⟨l, hl⟩; omega
      · exact hodd
    rcases hd_odd with ⟨k, hk⟩
    omega
  obtain ⟨m, hm_eq⟩ := hd_dvd_n
  have hm_pos : 0 < m := by rcases hn with ⟨k, rfl⟩; nlinarith
  obtain ⟨c, hc_eq⟩ := hd_dvd_a
  -- Rows 0, m, 2*m satisfy: Row(2m) - (q^c + 1) Row(m) + q^c Row(0) = 0
  let i0 : Fin n := ⟨0, by nlinarith⟩
  let i1 : Fin n := ⟨m, by nlinarith⟩
  let i2 : Fin n := ⟨2 * m, by nlinarith⟩
  have hshift : ∀ (j : Fin n) (hj : j.val + m < n) (k : Fin n),
      qint q ((a * ((⟨j.val + m, hj⟩ : Fin n) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n) =
        q ^ c * qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n) + qint q c := by
    intro j hj k
    have hnum : a * ((j.val + m : ℕ) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ) =
        (a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) + c * (n : ℤ) := by
      have hmn : (n : ℤ) = (d : ℤ) * (m : ℤ) := by exact_mod_cast hm_eq
      rw [hmn, hc_eq]; push_cast; ring
    have hdiv : (a * ((⟨j.val + m, hj⟩ : Fin n) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n =
        (a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n + c := by
      change (a * ((j.val + m : ℕ) + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / (n : ℤ) = _
      rw [hnum, Int.add_mul_ediv_right _ _ (by rcases hn with ⟨l, rfl⟩; positivity)]
    rw [hdiv]
    unfold qint
    rw [zpow_add₀ hq0]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    field_simp [h1q]; ring
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k =>
    qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)
  change M.det = 0
  have hlin : ∀ k : Fin n, M i2 k = (q ^ c + 1) * M i1 k + (-q ^ c) * M i0 k := by
    intro k
    have h1 : M i1 k = q ^ c * M i0 k + qint q c := by
      simpa [M, i0, i1] using hshift i0 (by dsimp only [i0]; nlinarith) k
    have h2 : M i2 k = q ^ c * M i1 k + qint q c := by
      have hsh := hshift i1 (by dsimp only [i1]; nlinarith) k
      have hi2_eq : (⟨i1.val + m, by dsimp only [i1]; nlinarith⟩ : Fin n) = i2 := Fin.ext (by dsimp only [i1, i2]; omega)
      rw [hi2_eq] at hsh
      exact hsh
    linarith
  have hi20 : i2 ≠ i0 := by intro h; have := congr_arg Fin.val h; dsimp only [i0, i2] at this; omega
  have hi21 : i2 ≠ i1 := by intro h; have := congr_arg Fin.val h; dsimp only [i1, i2] at this; omega
  have hupd : M = M.updateRow i2 ((q ^ c + 1) • M i1 + (-q ^ c) • M i0) := by
    ext i k
    by_cases hi : i = i2
    · subst hi
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlin k]
    · simp [hi]
  rw [hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    Matrix.det_zero_of_row_eq hi21 (by simp [Matrix.updateRow_ne hi21.symm]),
    Matrix.det_zero_of_row_eq hi20 (by simp [Matrix.updateRow_ne hi20.symm])]
  ring

private lemma det_floor_zero_of_not_coprime_right {a : ℤ} {n : ℕ} (hn : Odd n)
    (hnot : ¬ IsCoprime (a + 1) (n : ℤ)) {q : ℝ} (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (Matrix.of fun j k : Fin n =>
      qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)).det = 0 := by
  let d : ℕ := Int.gcd (a + 1) (n : ℤ)
  have hd_dvd_n : d ∣ n := by exact_mod_cast Int.gcd_dvd_right (a + 1) (n : ℤ)
  have hd_dvd_a : (d : ℤ) ∣ (a + 1) := Int.gcd_dvd_left (a + 1) (n : ℤ)
  have hd_ne1 : d ≠ 1 := fun h => hnot (Int.isCoprime_iff_gcd_eq_one.mpr h)
  have hd_pos : 0 < d := Nat.gcd_pos_of_pos_right _ (by rcases hn with ⟨k, rfl⟩; omega)
  have hd_ge3 : 3 ≤ d := by
    have hd_odd : Odd d := by
      rcases Nat.even_or_odd d with ⟨k, hk⟩ | hodd
      · exfalso; obtain ⟨m, hm⟩ := hd_dvd_n
        have h2 : n = 2 * (k * m) := by rw [hm, hk]; ring
        rcases hn with ⟨l, hl⟩; omega
      · exact hodd
    rcases hd_odd with ⟨k, hk⟩
    omega
  obtain ⟨m, hm_eq⟩ := hd_dvd_n
  have hm_pos : 0 < m := by rcases hn with ⟨k, rfl⟩; nlinarith
  obtain ⟨c, hc_eq⟩ := hd_dvd_a
  let i0 : Fin n := ⟨0, by nlinarith⟩
  let i1 : Fin n := ⟨m, by nlinarith⟩
  let i2 : Fin n := ⟨2 * m, by nlinarith⟩
  let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k =>
    qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)
  change M.det = 0
  rw [← Matrix.det_transpose]
  have hshift : ∀ (k : Fin n) (hk : k.val + m < n) (j : Fin n),
      Mᵀ ⟨k.val + m, hk⟩ j = q ^ (-c) * Mᵀ k j + qint q (-c) := by
    intro k hk j
    simp only [Matrix.transpose_apply, M, Matrix.of_apply]
    have hnum : a * (j + 1 : ℤ) - (a + 1) * ((k.val + m : ℕ) + 1 : ℤ) =
        (a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) + (-c) * (n : ℤ) := by
      have hmn : (n : ℤ) = (d : ℤ) * (m : ℤ) := by exact_mod_cast hm_eq
      rw [hmn, hc_eq]; push_cast; ring
    have hdiv : (a * (j + 1 : ℤ) - (a + 1) * ((⟨k.val + m, hk⟩ : Fin n) + 1 : ℤ)) / n =
        (a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n + (-c) := by
      change (a * (j + 1 : ℤ) - (a + 1) * ((k.val + m : ℕ) + 1 : ℤ)) / (n : ℤ) = _
      rw [hnum, Int.add_mul_ediv_right _ _ (by rcases hn with ⟨l, rfl⟩; positivity)]
    rw [hdiv]
    unfold qint
    rw [zpow_add₀ hq0]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    field_simp [h1q]; ring
  have hlin : ∀ j : Fin n, Mᵀ i2 j = (q ^ (-c) + 1) * Mᵀ i1 j + (-q ^ (-c)) * Mᵀ i0 j := by
    intro j
    have h1 : Mᵀ i1 j = q ^ (-c) * Mᵀ i0 j + qint q (-c) := by
      simpa [i0, i1] using hshift i0 (by dsimp only [i0]; nlinarith) j
    have h2 : Mᵀ i2 j = q ^ (-c) * Mᵀ i1 j + qint q (-c) := by
      have hsh := hshift i1 (by dsimp only [i1]; nlinarith) j
      have hi2_eq : (⟨i1.val + m, by dsimp only [i1]; nlinarith⟩ : Fin n) = i2 := Fin.ext (by dsimp only [i1, i2]; omega)
      rw [hi2_eq] at hsh
      exact hsh
    linarith
  have hi20 : i2 ≠ i0 := by intro h; have := congr_arg Fin.val h; dsimp only [i0, i2] at this; omega
  have hi21 : i2 ≠ i1 := by intro h; have := congr_arg Fin.val h; dsimp only [i1, i2] at this; omega
  have hupd : Mᵀ = Mᵀ.updateRow i2 ((q ^ (-c) + 1) • Mᵀ i1 + (-q ^ (-c)) • Mᵀ i0) := by
    ext i j
    by_cases hi : i = i2
    · subst hi
      simp only [Matrix.updateRow_self, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hlin j]
    · simp [hi]
  rw [hupd, Matrix.det_updateRow_add, Matrix.det_updateRow_smul, Matrix.det_updateRow_smul,
    Matrix.det_zero_of_row_eq hi21 (by simp [Matrix.updateRow_ne hi21.symm]),
    Matrix.det_zero_of_row_eq hi20 (by simp [Matrix.updateRow_ne hi20.symm])]
  ring

private lemma exponent_sum_bijection {a : ℤ} {n : ℕ} [NeZero n] (hn2 : 2 ≤ n)
    {q : ℝ}
    (σ τ : Equiv.Perm (Fin n)) (q' p' : Fin n → ℤ)
    (hσ_mod : ∀ j : Fin n, (((σ j).val + 1 : ℕ) : ZMod n) = (a : ZMod n) * ((j.val + 1 : ℕ) : ZMod n))
    (hτ_mod : ∀ k : Fin n, (((τ k).val + 1 : ℕ) : ZMod n) = ((a + 1 : ℤ) : ZMod n) * ((k.val + 1 : ℕ) : ZMod n))
    (hq'_exact : ∀ r : Fin n, q' r * (n : ℤ) + (r.val + 1 : ℤ) = a * ((σ.symm r).val + 1 : ℤ))
    (hp'_exact : ∀ s : Fin n, p' s * (n : ℤ) + (s.val + 1 : ℤ) = (a + 1) * ((τ.symm s).val + 1 : ℤ)) :
    (∑ r : Fin n, q ^ (p' r - q' r)) -
      (∑ r : Fin n, if _h : r.val = 0 then q ^ (p' r - q' ⟨n - 1, by omega⟩ - 1)
        else q ^ (p' r - q' ⟨r.val - 1, by omega⟩)) = q - 1 := by
  have hn_pos : 0 < n := by omega
  let negTerm : Fin n → ℝ := fun t =>
    if h : t.val + 1 = n then q ^ (p' ⟨0, hn_pos⟩ - q' t - 1)
    else q ^ (p' ⟨t.val + 1, by omega⟩ - q' t)
  have hneg_eq : (∑ r : Fin n, if h : r.val = 0 then q ^ (p' r - q' ⟨n - 1, by omega⟩ - 1)
      else q ^ (p' r - q' ⟨r.val - 1, by omega⟩)) = ∑ t : Fin n, negTerm t := by
    refine Finset.sum_bij (fun r _ => if h : r.val = 0 then (⟨n - 1, by omega⟩ : Fin n) else ⟨r.val - 1, by omega⟩)
      (fun _ _ => Finset.mem_univ _) ?_ ?_ ?_
    · intro r₁ _ r₂ _ heq
      split_ifs at heq with h1 h2
      · exact Fin.ext (by omega)
      · exfalso; have hval := congr_arg Fin.val heq; simp only at hval; omega
      · exfalso; have hval := congr_arg Fin.val heq; simp only at hval; omega
      · exact Fin.ext (by have hval := congr_arg Fin.val heq; simp only at hval; omega)
    · intro t _
      by_cases ht : t.val + 1 = n
      · refine ⟨⟨0, hn_pos⟩, Finset.mem_univ _, ?_⟩
        simp only [↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
      · refine ⟨⟨t.val + 1, by omega⟩, Finset.mem_univ _, ?_⟩
        have h0 : t.val + 1 ≠ 0 := by omega
        simp only [h0, ↓reduceDIte]; exact Fin.ext (by dsimp only; omega)
    · intro r _
      dsimp only [negTerm]
      split_ifs with hr0 h1 h2
      · have hr_eq : r = ⟨0, hn_pos⟩ := Fin.ext hr0
        rw [hr_eq]
      · exfalso; simp only at h1; omega
      · exfalso; simp only at h2; omega
      · rw [show (⟨(⟨r.val - 1, by omega⟩ : Fin n).val + 1, by omega⟩ : Fin n) = r from
          Fin.ext (by dsimp only; omega)]
  rw [hneg_eq]
  let sLast : Fin n := ⟨n - 1, by omega⟩
  let t0 : Fin n := σ ⟨0, hn_pos⟩
  have hσ_last : σ sLast = sLast := by
    have h := hσ_mod sLast
    have hval : ((sLast.val + 1 : ℕ) : ZMod n) = 0 := by
      have : sLast.val + 1 = n := by dsimp only [sLast]; omega
      rw [this, ZMod.natCast_self]
    rw [hval, mul_zero] at h
    have hval2 : (σ sLast).val + 1 = n := by
      have hdvd : n ∣ (σ sLast).val + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h
      have hle : (σ sLast).val + 1 ≤ n := (σ sLast).isLt
      have hpos : 0 < (σ sLast).val + 1 := by omega
      exact Nat.le_antisymm hle (Nat.le_of_dvd hpos hdvd)
    exact Fin.ext (by change (σ sLast).val = n - 1; omega)
  have hτ_last : τ sLast = sLast := by
    have h := hτ_mod sLast
    have hval : ((sLast.val + 1 : ℕ) : ZMod n) = 0 := by
      have : sLast.val + 1 = n := by dsimp only [sLast]; omega
      rw [this, ZMod.natCast_self]
    rw [hval, mul_zero] at h
    have hval2 : (τ sLast).val + 1 = n := by
      have hdvd : n ∣ (τ sLast).val + 1 := (ZMod.natCast_eq_zero_iff _ _).mp h
      have hle : (τ sLast).val + 1 ≤ n := (τ sLast).isLt
      have hpos : 0 < (τ sLast).val + 1 := by omega
      exact Nat.le_antisymm hle (Nat.le_of_dvd hpos hdvd)
    exact Fin.ext (by change (τ sLast).val = n - 1; omega)
  have hpos_last : q ^ (p' sLast - q' sLast) = q := by
    have h1 : σ.symm sLast = sLast := (Equiv.symm_apply_eq σ).mpr hσ_last.symm
    have h2 : τ.symm sLast = sLast := (Equiv.symm_apply_eq τ).mpr hτ_last.symm
    have hq_val : q' sLast = a - 1 := by
      have := hq'_exact sLast
      rw [h1] at this
      have hs : (sLast.val + 1 : ℤ) = (n : ℤ) := by dsimp only [sLast]; omega
      rw [hs] at this
      have hn0 : (n : ℤ) ≠ 0 := by positivity
      nlinarith
    have hp_val : p' sLast = a := by
      have := hp'_exact sLast
      rw [h2] at this
      have hs : (sLast.val + 1 : ℤ) = (n : ℤ) := by dsimp only [sLast]; omega
      rw [hs] at this
      have hn0 : (n : ℤ) ≠ 0 := by positivity
      nlinarith
    rw [hp_val, hq_val, sub_sub_cancel, zpow_one]
  have hneg_t0 : negTerm t0 = 1 := by
    have ht0_ne_last : t0 ≠ sLast := by
      intro h
      have : (⟨0, hn_pos⟩ : Fin n) = sLast := σ.injective (h.trans hσ_last.symm)
      have hval := congr_arg Fin.val this; dsimp only [sLast] at hval; omega
    have ht0_lt : t0.val + 1 ≠ n := fun h => ht0_ne_last (Fin.ext (by dsimp only [sLast]; omega))
    have hτ_0 : τ ⟨0, hn_pos⟩ = ⟨t0.val + 1, by omega⟩ := by
      have h1 := hσ_mod ⟨0, hn_pos⟩
      have h2 := hτ_mod ⟨0, hn_pos⟩
      have heq_mod : (((τ ⟨0, hn_pos⟩).val + 1 : ℕ) : ZMod n) = (((t0.val + 1 + 1 : ℕ) : ZMod n)) := by
        simp only [Nat.cast_add, Nat.cast_one] at h1 h2 ⊢
        rw [h2]; dsimp only [t0]; rw [h1]; push_cast; ring
      have hlt1 : (τ ⟨0, hn_pos⟩).val + 1 ≤ n := (τ ⟨0, hn_pos⟩).isLt
      have hlt2 : t0.val + 1 + 1 ≤ n := by omega
      have hdvd : (n : ℤ) ∣ (((τ ⟨0, hn_pos⟩).val + 1 : ℤ) - (t0.val + 1 + 1 : ℤ)) := by
        rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at heq_mod ⊢; exact sub_eq_zero.mpr heq_mod
      have hval_eq : (τ ⟨0, hn_pos⟩).val = t0.val + 1 := by
        obtain ⟨c, hc⟩ := hdvd
        have hc0 : c = 0 := by nlinarith
        rw [hc0, mul_zero] at hc
        omega
      exact Fin.ext hval_eq
    have hq_t0 : q' t0 * (n : ℤ) + (t0.val + 1 : ℤ) = a := by
      have := hq'_exact t0
      rw [show σ.symm t0 = ⟨0, hn_pos⟩ from Equiv.symm_apply_apply σ _] at this
      simpa using this
    have hp_t0 : p' ⟨t0.val + 1, by omega⟩ * (n : ℤ) + (t0.val + 1 + 1 : ℤ) = a + 1 := by
      have := hp'_exact ⟨t0.val + 1, by omega⟩
      rw [show τ.symm ⟨t0.val + 1, by omega⟩ = ⟨0, hn_pos⟩ from (Equiv.symm_apply_eq τ).mpr hτ_0.symm] at this
      simpa [add_assoc] using this
    have heq_qp : p' ⟨t0.val + 1, by omega⟩ = q' t0 := by
      have hn0 : (n : ℤ) ≠ 0 := by positivity
      nlinarith
    dsimp only [negTerm]
    rw [dif_neg ht0_lt, heq_qp, sub_self, zpow_zero]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ sLast),
    ← Finset.add_sum_erase _ _ (Finset.mem_univ t0), hpos_last, hneg_t0]
  have hmatch : (∑ s ∈ Finset.univ.erase sLast, q ^ (p' s - q' s)) =
      ∑ t ∈ Finset.univ.erase t0, negTerm t := by
    refine Finset.sum_bij (fun s hs =>
        have hne : σ.symm s ≠ sLast := fun h => (Finset.mem_erase.mp hs).1 (by
          rw [← Equiv.apply_symm_apply σ s, h, hσ_last])
        have hlt : (σ.symm s).val + 1 < n := by
          have := (σ.symm s).isLt
          have : (σ.symm s).val ≠ n - 1 := fun h => hne (Fin.ext h)
          omega
        σ ⟨(σ.symm s).val + 1, hlt⟩) ?_ ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_erase, Finset.mem_univ, and_true]
      intro heq
      have h0 := σ.injective heq
      have hval := congr_arg Fin.val h0
      simp at hval
    · intro s₁ hs₁ s₂ hs₂ heq
      have h1 := σ.injective heq
      have h2 := congr_arg Fin.val h1
      simp only at h2
      have h3 : σ.symm s₁ = σ.symm s₂ := Fin.ext (by omega)
      exact σ.symm.injective h3
    · intro t ht
      have hne0 : (σ.symm t).val ≠ 0 := by
        intro h0
        apply (Finset.mem_erase.mp ht).1
        have : σ.symm t = ⟨0, hn_pos⟩ := Fin.ext h0
        rw [← Equiv.apply_symm_apply σ t, this]
      let s : Fin n := σ ⟨(σ.symm t).val - 1, by omega⟩
      have hs_mem : s ∈ Finset.univ.erase sLast := by
        simp only [Finset.mem_erase, Finset.mem_univ, and_true]
        intro hs_eq
        have h1 : (⟨(σ.symm t).val - 1, by omega⟩ : Fin n) = sLast :=
          σ.injective (hs_eq.trans hσ_last.symm)
        have hval := congr_arg Fin.val h1
        have hlt := (σ.symm t).isLt
        simp only [sLast] at hval; omega
      refine ⟨s, hs_mem, ?_⟩
      simp only [s, Equiv.symm_apply_apply]
      have heq_fin : (⟨(σ.symm t).val - 1 + 1, by omega⟩ : Fin n) = σ.symm t :=
        Fin.ext (by dsimp only; omega)
      rw [heq_fin, Equiv.apply_symm_apply]
    · intro s hs
      have hne_s : s ≠ sLast := (Finset.mem_erase.mp hs).1
      have hne_σ : σ.symm s ≠ sLast := fun h => hne_s (by rw [← Equiv.apply_symm_apply σ s, h, hσ_last])
      have hne_τ : τ.symm s ≠ sLast := fun h => hne_s (by rw [← Equiv.apply_symm_apply τ s, h, hτ_last])
      have hlt_σ : (σ.symm s).val + 1 < n := by
        have := (σ.symm s).isLt
        have : (σ.symm s).val ≠ n - 1 := fun h => hne_σ (Fin.ext h)
        omega
      have hlt_τ : (τ.symm s).val + 1 < n := by
        have := (τ.symm s).isLt
        have : (τ.symm s).val ≠ n - 1 := fun h => hne_τ (Fin.ext h)
        omega
      set t : Fin n := σ ⟨(σ.symm s).val + 1, hlt_σ⟩
      have hqt : q' t * (n : ℤ) + (t.val + 1 : ℤ) = (q' s * (n : ℤ) + (s.val + 1 : ℤ)) + a := by
        have h1 := hq'_exact t
        rw [show σ.symm t = ⟨(σ.symm s).val + 1, hlt_σ⟩ from Equiv.symm_apply_apply σ _] at h1
        have h2 := hq'_exact s
        push_cast at h1 ⊢
        linarith
      set rNext : Fin n := τ ⟨(τ.symm s).val + 1, hlt_τ⟩
      have hpr : p' rNext * (n : ℤ) + (rNext.val + 1 : ℤ) = (p' s * (n : ℤ) + (s.val + 1 : ℤ)) + (a + 1) := by
        have h1 := hp'_exact rNext
        rw [show τ.symm rNext = ⟨(τ.symm s).val + 1, hlt_τ⟩ from Equiv.symm_apply_apply τ _] at h1
        have h2 := hp'_exact s
        push_cast at h1 ⊢
        linarith
      have hmod_rt : ((rNext.val + 1 : ℕ) : ZMod n) = ((t.val + 1 : ℕ) : ZMod n) + 1 := by
        have h1 := hτ_mod ⟨(τ.symm s).val + 1, hlt_τ⟩
        have h2 := hσ_mod ⟨(σ.symm s).val + 1, hlt_σ⟩
        have h3 := hτ_mod (τ.symm s)
        have h4 := hσ_mod (σ.symm s)
        rw [Equiv.apply_symm_apply] at h3 h4
        dsimp only [rNext, t]
        rw [h1, h2]
        push_cast at h3 h4 ⊢
        linear_combination -h3 + h4
      dsimp only [negTerm]
      by_cases ht_last : t.val + 1 = n
      · rw [dif_pos ht_last]
        have hr_eq : rNext = ⟨0, hn_pos⟩ := by
          rw [ht_last, ZMod.natCast_self, zero_add] at hmod_rt
          have hdvd : (n : ℤ) ∣ ((rNext.val + 1 : ℤ) - 1) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at hmod_rt ⊢; exact sub_eq_zero.mpr hmod_rt
          obtain ⟨c, hc⟩ := hdvd
          have hrlt : rNext.val < n := rNext.isLt
          have hc0 : c = 0 := by nlinarith
          rw [hc0, mul_zero] at hc
          exact Fin.ext (by change rNext.val = 0; omega)
        rw [hr_eq] at hpr
        have hexp : p' s - q' s = p' ⟨0, hn_pos⟩ - q' t - 1 := by
          have hn0 : (n : ℤ) ≠ 0 := by positivity
          have hts : (t.val + 1 : ℤ) = (n : ℤ) := by omega
          have hr0 : ((⟨0, hn_pos⟩ : Fin n).val + 1 : ℤ) = 1 := by simp
          rw [hr0] at hpr
          rw [hts] at hqt
          nlinarith
        rw [hexp]
      · rw [dif_neg ht_last]
        have hr_eq : rNext = ⟨t.val + 1, by omega⟩ := by
          have hdvd : (n : ℤ) ∣ ((rNext.val + 1 : ℤ) - (t.val + 1 + 1 : ℤ)) := by
            rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]; push_cast at hmod_rt ⊢; exact sub_eq_zero.mpr hmod_rt
          obtain ⟨c, hc⟩ := hdvd
          have hrlt : rNext.val < n := rNext.isLt
          have htlt : t.val + 1 < n := by have := t.isLt; omega
          have hc0 : c = 0 := by nlinarith
          rw [hc0, mul_zero] at hc
          exact Fin.ext (by change rNext.val = t.val + 1; omega)
        rw [hr_eq] at hpr
        have hexp : p' s - q' s = p' ⟨t.val + 1, by omega⟩ - q' t := by
          have hn0 : (n : ℤ) ≠ 0 := by positivity
          have hr1 : ((⟨t.val + 1, by omega⟩ : Fin n).val + 1 : ℤ) = (t.val + 1 : ℤ) + 1 := by simp
          rw [hr1] at hpr
          nlinarith
        rw [hexp]
  rw [hmatch]; ring

private lemma det_floor_main (a : ℤ) (n : ℕ) (hn : Odd n) (q : ℝ) (hq0 : q ≠ 0) (hq1 : q ≠ 1) :
    (Matrix.of fun j k : Fin n =>
      qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)).det =
    -(jacobiSym (a * (a + 1)) n : ℝ) * q ^ ((1 - 3 * (n : ℤ)) / 2) := by
  have hn_pos : 0 < n := by rcases hn with ⟨k, rfl⟩; omega
  rcases eq_or_ne n 1 with rfl | hn1
  · -- n = 1 case
    rw [Matrix.det_fin_one]
    simp only [Matrix.of_apply, Fin.val_zero, Nat.cast_zero, zero_add, mul_one, jacobiSym.one_right,
      Int.cast_one, Nat.cast_one]
    have h1 : (a - (a + 1)) / (1 : ℤ) = -1 := by omega
    have h2 : (1 - 3 : ℤ) / 2 = -1 := by omega
    rw [h1, h2]
    unfold qint
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    rw [zpow_neg_one]
    field_simp [hq0, h1q]; ring
  have hn2 : 2 ≤ n := by omega
  by_cases hcop1 : IsCoprime a (n : ℤ)
  · by_cases hcop2 : IsCoprime (a + 1) (n : ℤ)
    · -- Main case: both a and a + 1 are coprime to n, and n ≥ 3 is odd
      have : NeZero n := ⟨Nat.ne_of_gt hn_pos⟩
      have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
      have h1qi : 1 - q⁻¹ ≠ 0 := by
        intro h; apply hq1; exact inv_eq_one.mp (by linarith)
      -- Bijection e : Fin n ≃ ZMod n via j ↦ (j.val + 1 : ZMod n)
      let e : Fin n ≃ ZMod n :=
        (ZMod.finEquiv n).toEquiv.trans (Equiv.addRight (1 : ZMod n))
      let ua : (ZMod n)ˣ := ZMod.unitOfCoprime (a.emod n).toNat (by
        have hnn : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a (by positivity)
        have hcop_mod : IsCoprime (a % (n : ℤ)) (n : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_emod]
          exact Int.isCoprime_iff_gcd_eq_one.mp hcop1
        have hnat : (a % (n : ℤ)).toNat = (a % (n : ℤ)).natAbs := by omega
        change (a % (n : ℤ)).toNat.Coprime n
        rw [hnat]
        simpa using Int.isCoprime_iff_nat_coprime.mp hcop_mod)
      let ub : (ZMod n)ˣ := ZMod.unitOfCoprime ((a + 1).emod n).toNat (by
        have hnn : 0 ≤ (a + 1) % (n : ℤ) := Int.emod_nonneg (a + 1) (by positivity)
        have hcop_mod : IsCoprime ((a + 1) % (n : ℤ)) (n : ℤ) := by
          rw [Int.isCoprime_iff_gcd_eq_one, Int.gcd_emod]
          exact Int.isCoprime_iff_gcd_eq_one.mp hcop2
        have hnat : ((a + 1) % (n : ℤ)).toNat = ((a + 1) % (n : ℤ)).natAbs := by omega
        change ((a + 1) % (n : ℤ)).toNat.Coprime n
        rw [hnat]
        simpa using Int.isCoprime_iff_nat_coprime.mp hcop_mod)
      have hua : (ua : ZMod n) = (a : ZMod n) := by
        have hnn : 0 ≤ a % (n : ℤ) := Int.emod_nonneg a (by positivity)
        change ((a % (n : ℤ)).toNat : ZMod n) = (a : ZMod n)
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
      have hub : (ub : ZMod n) = ((a + 1 : ℤ) : ZMod n) := by
        have hnn : 0 ≤ (a + 1) % (n : ℤ) := Int.emod_nonneg (a + 1) (by positivity)
        change (((a + 1) % (n : ℤ)).toNat : ZMod n) = ((a + 1 : ℤ) : ZMod n)
        rw [← Int.cast_natCast, Int.toNat_of_nonneg hnn, ZMod.intCast_mod]
      -- Permutations σ, τ on Fin n corresponding to multiplication by a and a + 1 on {1, ..., n}
      let σ : Equiv.Perm (Fin n) := e.trans ((mulPermZMod ua).trans e.symm)
      let τ : Equiv.Perm (Fin n) := e.trans ((mulPermZMod ub).trans e.symm)
      have hsign_σ : (Equiv.Perm.sign σ : ℤ) = jacobiSym a n := by
        have h1 := Equiv.Perm.sign_permCongr e.symm (mulPermZMod ua)
        have h2 : σ = e.symm.permCongr (mulPermZMod ua) := rfl
        rw [h2, h1]
        exact zolotarev_odd a n hn ua hua
      have hsign_τ : (Equiv.Perm.sign τ : ℤ) = jacobiSym (a + 1) n := by
        have h1 := Equiv.Perm.sign_permCongr e.symm (mulPermZMod ub)
        have h2 : τ = e.symm.permCongr (mulPermZMod ub) := rfl
        rw [h2, h1]
        exact zolotarev_odd (a + 1) n hn ub hub
      -- Key congruence: (σ j).val + 1 ≡ a * (j.val + 1) (mod n)
      have he_apply : ∀ x : Fin n, e x = ((x.val + 1 : ℕ) : ZMod n) := by
        intro x
        change (ZMod.finEquiv n x : ZMod n) + 1 = ((x.val + 1 : ℕ) : ZMod n)
        rw [Nat.cast_add, Nat.cast_one]
        congr 1
        have hval : (ZMod.finEquiv n x : ZMod n).val = x.val := by
          cases n with
          | zero => exact absurd rfl (NeZero.ne 0)
          | succ m => rfl
        rw [← hval, ZMod.natCast_zmod_val]
      have hσ_mod : ∀ j : Fin n, (((σ j).val + 1 : ℕ) : ZMod n) = (a : ZMod n) * ((j.val + 1 : ℕ) : ZMod n) := by
        intro j
        rw [← he_apply (σ j), ← he_apply j]
        simp [σ, hua]
      have hτ_mod : ∀ k : Fin n, (((τ k).val + 1 : ℕ) : ZMod n) = ((a + 1 : ℤ) : ZMod n) * ((k.val + 1 : ℕ) : ZMod n) := by
        intro k
        rw [← he_apply (τ k), ← he_apply k]
        simp [τ, hub]
      -- Quotients q'_r and p'_s indexed by r, s ∈ Fin n
      let q' : Fin n → ℤ := fun r => (a * ((σ.symm r).val + 1 : ℤ) - (r.val + 1 : ℤ)) / (n : ℤ)
      let p' : Fin n → ℤ := fun s => ((a + 1) * ((τ.symm s).val + 1 : ℤ) - (s.val + 1 : ℤ)) / (n : ℤ)
      have hq'_exact : ∀ r : Fin n, q' r * (n : ℤ) + (r.val + 1 : ℤ) = a * ((σ.symm r).val + 1 : ℤ) := by
        intro r
        have hdiv : (n : ℤ) ∣ (a * ((σ.symm r).val + 1 : ℤ) - (r.val + 1 : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have h := hσ_mod (σ.symm r)
          rw [Equiv.apply_symm_apply] at h
          push_cast at h
          linear_combination -h
        have := Int.ediv_mul_cancel hdiv
        dsimp only [q']; linarith
      have hp'_exact : ∀ s : Fin n, p' s * (n : ℤ) + (s.val + 1 : ℤ) = (a + 1) * ((τ.symm s).val + 1 : ℤ) := by
        intro s
        have hdiv : (n : ℤ) ∣ ((a + 1) * ((τ.symm s).val + 1 : ℤ) - (s.val + 1 : ℤ)) := by
          rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
          push_cast
          have h := hτ_mod (τ.symm s)
          rw [Equiv.apply_symm_apply] at h
          push_cast at h
          linear_combination -h
        have := Int.ediv_mul_cancel hdiv
        dsimp only [p']; linarith
      -- Permuted matrix A r s = (1 - q^(q' r) * q^(-p' s) * Tmat n q r s) / (1 - q)
      let M : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun j k =>
        qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)
      let A : Matrix (Fin n) (Fin n) ℝ := M.submatrix σ.symm τ.symm
      have hM_det : M.det = (jacobiSym (a * (a + 1)) n : ℝ) * A.det := by
        have h1 : A.det = (Equiv.Perm.sign σ.symm : ℝ) * (Equiv.Perm.sign τ.symm : ℝ) * M.det := by
          have hsub : A = (M.submatrix σ.symm id).submatrix id τ.symm := rfl
          rw [hsub, Matrix.det_permute', Matrix.det_permute, mul_assoc]
          ring
        have hs1 : (Equiv.Perm.sign σ.symm : ℝ) = (jacobiSym a n : ℝ) := by
          rw [Equiv.Perm.sign_symm]; exact_mod_cast hsign_σ
        have hs2 : (Equiv.Perm.sign τ.symm : ℝ) = (jacobiSym (a + 1) n : ℝ) := by
          rw [Equiv.Perm.sign_symm]; exact_mod_cast hsign_τ
        have hsq : (jacobiSym a n : ℝ) * (jacobiSym (a + 1) n : ℝ) *
            ((jacobiSym a n : ℝ) * (jacobiSym (a + 1) n : ℝ)) = 1 := by
          have h1s : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign σ : ℤ) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
          have h2s : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 := by
            rcases Int.units_eq_one_or (Equiv.Perm.sign τ) with h | h <;> simp [h]
          rw [← hsign_σ, ← hsign_τ]
          have hsqZ : (Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ) *
              ((Equiv.Perm.sign σ : ℤ) * (Equiv.Perm.sign τ : ℤ)) = 1 := by
            linear_combination h1s * ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ)) + h2s
          exact_mod_cast hsqZ
        rw [jacobiSym.mul_left, Int.cast_mul, h1, hs1, hs2]
        linear_combination -M.det * hsq
      -- Express A in terms of u, v, Tmat
      let u : Fin n → ℝ := fun r => q ^ (q' r)
      let v : Fin n → ℝ := fun s => q ^ (-p' s)
      have hA_eq : A = (1 - q)⁻¹ • (Matrix.of (fun _ _ => (1 : ℝ)) - Matrix.diagonal u * Tmat n q * Matrix.diagonal v) := by
        ext r s
        simp only [A, M, Matrix.submatrix_apply, Matrix.of_apply, Matrix.smul_apply, smul_eq_mul,
          Matrix.sub_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, Tmat, qint, div_eq_inv_mul]
        congr 1
        have hnum : a * ((σ.symm r).val + 1 : ℤ) - (a + 1) * ((τ.symm s).val + 1 : ℤ) =
            (q' r - p' s) * (n : ℤ) + ((r.val + 1 : ℤ) - (s.val + 1 : ℤ)) := by
          linarith [hq'_exact r, hp'_exact s]
        have hdiv : (a * ((σ.symm r).val + 1 : ℤ) - (a + 1) * ((τ.symm s).val + 1 : ℤ)) / (n : ℤ) =
            (q' r - p' s) + ((r.val + 1 : ℤ) - (s.val + 1 : ℤ)) / (n : ℤ) := by
          rw [hnum, Int.mul_add_ediv_right _ _ (by positivity)]
        have hrem : ((r.val + 1 : ℤ) - (s.val + 1 : ℤ)) / (n : ℤ) = if s ≤ r then 0 else -1 := by
          by_cases hsr : s ≤ r
          · rw [if_pos hsr]
            have h1 : (0 : ℤ) ≤ (r.val + 1 : ℤ) - (s.val + 1 : ℤ) := by
              have := Fin.le_def.mp hsr; omega
            have h2 : (r.val + 1 : ℤ) - (s.val + 1 : ℤ) < (n : ℤ) := by omega
            exact Int.ediv_eq_zero_of_lt h1 h2
          · rw [if_neg hsr]
            have hlt : r.val < s.val := lt_of_not_ge (fun h => hsr (Fin.le_def.mpr h))
            have h1 : -(n : ℤ) ≤ (r.val + 1 : ℤ) - (s.val + 1 : ℤ) := by omega
            have h2 : (r.val + 1 : ℤ) - (s.val + 1 : ℤ) < 0 := by omega
            have h3 : ((r.val + 1 : ℤ) - (s.val + 1 : ℤ)) + 1 * (n : ℤ) =
                ((r.val + 1 : ℤ) - (s.val + 1 : ℤ) + (n : ℤ)) := by ring
            have h4 : (((r.val + 1 : ℤ) - (s.val + 1 : ℤ)) + 1 * (n : ℤ)) / (n : ℤ) = 0 :=
              Int.ediv_eq_zero_of_lt (by omega) (by omega)
            rw [Int.add_mul_ediv_right _ _ (by positivity)] at h4
            omega
        rw [hdiv, hrem, zpow_add₀ hq0, zpow_sub₀ hq0]
        dsimp only [u, v]
        congr 1
        split_ifs
        · rw [zpow_zero, mul_one, zpow_neg, div_eq_mul_inv]; ring
        · rw [zpow_neg_one, zpow_neg, div_eq_mul_inv]; ring
      -- Factor out -D_u * T * D_v
      let Du : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal u
      let Dv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal v
      let Du_inv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun r => (u r)⁻¹)
      let Dv_inv : Matrix (Fin n) (Fin n) ℝ := Matrix.diagonal (fun s => (v s)⁻¹)
      let w : Fin n → ℝ := fun r => ∑ s : Fin n, (v r)⁻¹ * Tinv n q r s * (u s)⁻¹
      have hfactor : Matrix.of (fun _ _ => (1 : ℝ)) - Du * Tmat n q * Dv =
          -(Du * Tmat n q * Dv) * (1 - Matrix.vecMulVec w (fun _ => (1 : ℝ))) := by
        have hDu : Du * Du_inv = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases h : i = j
          · subst h; simp [u, mul_inv_cancel₀ (zpow_ne_zero _ hq0)]
          · simp [h]
        have hDv : Dv * Dv_inv = 1 := by
          rw [Matrix.diagonal_mul_diagonal]
          ext i j
          by_cases h : i = j
          · subst h; simp [v, inv_mul_cancel₀ (zpow_ne_zero _ hq0)]
          · simp [h]
        have hprod : (Du * Tmat n q * Dv) * Matrix.vecMulVec w (fun _ : Fin n => (1 : ℝ)) =
            Matrix.of (fun (_ _ : Fin n) => (1 : ℝ)) := by
          have hw_eq : Matrix.vecMulVec w (fun _ : Fin n => (1 : ℝ)) =
              Dv_inv * Tinv n q * Du_inv * Matrix.of (fun (_ _ : Fin n) => (1 : ℝ)) := by
            ext r j
            rw [Matrix.mul_apply]
            simp only [Matrix.vecMulVec_apply, w, mul_one, Matrix.of_apply, Dv_inv, Du_inv,
              Matrix.mul_diagonal, Matrix.diagonal_mul]
          rw [hw_eq]
          calc (Du * Tmat n q * Dv) * (Dv_inv * Tinv n q * Du_inv * Matrix.of (fun _ _ => (1 : ℝ)))
              = Du * Tmat n q * (Dv * Dv_inv) * Tinv n q * Du_inv * Matrix.of (fun _ _ => (1 : ℝ)) := by
                simp only [Matrix.mul_assoc]
            _ = Du * (Tmat n q * Tinv n q) * Du_inv * Matrix.of (fun _ _ => (1 : ℝ)) := by
                rw [hDv, Matrix.mul_one]; simp only [Matrix.mul_assoc]
            _ = (Du * Du_inv) * Matrix.of (fun _ _ => (1 : ℝ)) := by
                rw [Tmat_mul_Tinv hn2 hq0 hq1, Matrix.mul_one]
            _ = Matrix.of (fun _ _ => (1 : ℝ)) := by rw [hDu, Matrix.one_mul]
        rw [Matrix.neg_mul, Matrix.mul_sub, Matrix.mul_one, hprod]
        abel
      -- Compute ∑ r, w r = q via the cyclic bijection on exponents!
      have hsum_w : (∑ r : Fin n, w r) = q := by
        have hquad : (1 - q⁻¹) * (∑ r : Fin n, w r) = q - 1 := by
          rw [Finset.mul_sum]
          have hrow : ∀ r : Fin n, (1 - q⁻¹) * w r =
              q ^ (p' r - q' r) -
              (if h : r.val = 0 then q ^ (p' r - q' ⟨n - 1, by omega⟩ - 1)
               else q ^ (p' r - q' ⟨r.val - 1, by omega⟩)) := by
            intro r
            dsimp only [w]
            rw [Finset.mul_sum]
            by_cases hr0 : r.val = 0
            · let sLast : Fin n := ⟨n - 1, by omega⟩
              have hrs : sLast ≠ r := by intro h; have := congr_arg Fin.val h; dsimp only [sLast] at this; omega
              have hsum : (∑ s : Fin n, (1 - q⁻¹) * ((v r)⁻¹ * Tinv n q r s * (u s)⁻¹)) =
                  (1 - q⁻¹) * ((v r)⁻¹ * Tinv n q r r * (u r)⁻¹) +
                  (1 - q⁻¹) * ((v r)⁻¹ * Tinv n q r sLast * (u sLast)⁻¹) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
                congr 1
                refine Finset.sum_eq_single sLast (fun s hs hsn => ?_)
                  (fun h => absurd (Finset.mem_erase.mpr ⟨hrs, Finset.mem_univ _⟩) h)
                have hsr : r ≠ s := (Finset.mem_erase.mp hs).1.symm
                have h2 : s.val + 1 ≠ r.val := by omega
                have h3 : s.val + 1 ≠ n := fun h => hsn (Fin.ext (by dsimp only [sLast]; omega))
                simp [Tinv, hsr, h2, h3]
              rw [hsum, dif_pos hr0]
              have hT1 : Tinv n q r r = (1 - q⁻¹)⁻¹ := by simp [Tinv]
              have hT2 : Tinv n q r sLast = -(q⁻¹ * (1 - q⁻¹)⁻¹) := by
                have hn0 : n ≠ 0 := by omega
                have hr_eq0 : r = 0 := Fin.ext hr0
                have hs0 : (0 : Fin n) ≠ sLast := by rw [← hr_eq0]; exact hrs.symm
                have h3 : sLast.val + 1 = n := by dsimp only [sLast]; omega
                simp [Tinv, h3, hn0, hr_eq0, hs0]
              rw [hT1, hT2]
              dsimp only [u, v]
              rw [zpow_neg, inv_inv, zpow_sub₀ hq0, zpow_sub₀ hq0, zpow_sub₀ hq0, zpow_one]
              have hu1 : q ^ q' r ≠ 0 := zpow_ne_zero _ hq0
              have hu2 : q ^ q' sLast ≠ 0 := zpow_ne_zero _ hq0
              field_simp [h1qi, hq0, hu1, hu2]; ring
            · let rPrev : Fin n := ⟨r.val - 1, by omega⟩
              have hrp : rPrev ≠ r := by intro h; have := congr_arg Fin.val h; dsimp only [rPrev] at this; omega
              have hsum : (∑ s : Fin n, (1 - q⁻¹) * ((v r)⁻¹ * Tinv n q r s * (u s)⁻¹)) =
                  (1 - q⁻¹) * ((v r)⁻¹ * Tinv n q r r * (u r)⁻¹) +
                  (1 - q⁻¹) * ((v r)⁻¹ * Tinv n q r rPrev * (u rPrev)⁻¹) := by
                rw [← Finset.add_sum_erase _ _ (Finset.mem_univ r)]
                congr 1
                refine Finset.sum_eq_single rPrev (fun s hs hsn => ?_)
                  (fun h => absurd (Finset.mem_erase.mpr ⟨hrp, Finset.mem_univ _⟩) h)
                have hsr : r ≠ s := (Finset.mem_erase.mp hs).1.symm
                have h2 : s.val + 1 ≠ r.val := fun h => hsn (Fin.ext (by dsimp only [rPrev]; omega))
                have hr_ne0 : r ≠ 0 := fun h => hr0 (congr_arg Fin.val h)
                simp [Tinv, hsr, h2, hr_ne0]
              rw [hsum, dif_neg hr0]
              have hT1 : Tinv n q r r = (1 - q⁻¹)⁻¹ := by simp [Tinv]
              have hT2 : Tinv n q r rPrev = -(1 - q⁻¹)⁻¹ := by
                have h2 : rPrev.val + 1 = r.val := by dsimp only [rPrev]; omega
                simp [Tinv, hrp.symm, h2]
              rw [hT1, hT2]
              dsimp only [u, v]
              rw [zpow_neg, inv_inv, zpow_sub₀ hq0, zpow_sub₀ hq0]
              have hu1 : q ^ q' r ≠ 0 := zpow_ne_zero _ hq0
              have hu2 : q ^ q' rPrev ≠ 0 := zpow_ne_zero _ hq0
              field_simp [h1qi, hu1, hu2]; ring
          simp_rw [hrow]
          rw [Finset.sum_sub_distrib]
          exact exponent_sum_bijection hn2 σ τ q' p' hσ_mod hτ_mod hq'_exact hp'_exact
        have h1 : (1 - q⁻¹) * (∑ r : Fin n, w r) = (1 - q⁻¹) * q := by
          rw [hquad]; field_simp [hq0]
        exact mul_left_cancel₀ h1qi h1
      -- Sum of exponents: ∑ q' r - ∑ p' s = -(n + 1) / 2
      have hsum_qp : (∑ r : Fin n, q' r) - (∑ s : Fin n, p' s) = -((n + 1 : ℤ) / 2) := by
        have hsum_q : (∑ r : Fin n, q' r) * (n : ℤ) = (a - 1) * (∑ j : Fin n, (j.val + 1 : ℤ)) := by
          rw [Finset.sum_mul]
          have h1 : (∑ r : Fin n, q' r * (n : ℤ)) + (∑ r : Fin n, (r.val + 1 : ℤ)) =
              a * (∑ r : Fin n, ((σ.symm r).val + 1 : ℤ)) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun r _ => hq'_exact r
          have h2 : (∑ r : Fin n, ((σ.symm r).val + 1 : ℤ)) = ∑ j : Fin n, (j.val + 1 : ℤ) :=
            Equiv.sum_comp σ.symm (fun j : Fin n => (j.val + 1 : ℤ))
          rw [h2] at h1
          linarith
        have hsum_p : (∑ s : Fin n, p' s) * (n : ℤ) = a * (∑ k : Fin n, (k.val + 1 : ℤ)) := by
          rw [Finset.sum_mul]
          have h1 : (∑ s : Fin n, p' s * (n : ℤ)) + (∑ s : Fin n, (s.val + 1 : ℤ)) =
              (a + 1) * (∑ s : Fin n, ((τ.symm s).val + 1 : ℤ)) := by
            rw [← Finset.sum_add_distrib, Finset.mul_sum]
            exact Finset.sum_congr rfl fun s _ => hp'_exact s
          have h2 : (∑ s : Fin n, ((τ.symm s).val + 1 : ℤ)) = ∑ k : Fin n, (k.val + 1 : ℤ) :=
            Equiv.sum_comp τ.symm (fun k : Fin n => (k.val + 1 : ℤ))
          rw [h2] at h1
          linarith
        have htri : 2 * (∑ j : Fin n, (j.val + 1 : ℤ)) = (n : ℤ) * ((n : ℤ) + 1) := by
          have hnat_aux : ∀ N : ℕ, 2 * (∑ i ∈ Finset.range N, (i + 1)) = N * (N + 1) := by
            intro N
            induction N with
            | zero => simp
            | succ k ih => rw [Finset.sum_range_succ, mul_add, ih]; ring
          have hnat : 2 * (∑ j : Fin n, (j.val + 1)) = n * (n + 1) := by
            rw [Fin.sum_univ_eq_sum_range (fun i => i + 1) n]
            exact hnat_aux n
          exact_mod_cast hnat
        rcases hn with ⟨m, hm⟩
        have hn_int : (n : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
        have hdiv2 : ((n : ℤ) + 1) / 2 = (m : ℤ) + 1 := by omega
        rw [hdiv2]
        have hn0 : (n : ℤ) ≠ 0 := by positivity
        have hmul_eq : ((∑ r : Fin n, q' r) - (∑ s : Fin n, p' s)) * (n : ℤ) = -((m : ℤ) + 1) * (n : ℤ) := by
          nlinarith
        exact mul_right_cancel₀ hn0 hmul_eq
      -- Assemble A.det
      have hprod_zpow : ∀ f : Fin n → ℤ, (∏ r : Fin n, q ^ f r) = q ^ (∑ r : Fin n, f r) := by
        intro f
        have hgen : ∀ s : Finset (Fin n), (∏ r ∈ s, q ^ f r) = q ^ (∑ r ∈ s, f r) := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | @insert a s ha ih =>
            rw [Finset.prod_insert ha, Finset.sum_insert ha, ih, zpow_add₀ hq0]
        exact hgen Finset.univ
      have hA_det : A.det = -(q ^ ((1 - 3 * (n : ℤ)) / 2)) := by
        rw [hA_eq, Matrix.det_smul, Fintype.card_fin, hfactor, Matrix.det_mul, Matrix.det_neg,
          Fintype.card_fin, Matrix.det_mul, Matrix.det_mul,
          Matrix.det_diagonal, Matrix.det_diagonal,
          det_Tmat (by omega) q, det_one_sub_vecMulVec_ones w, hsum_w]
        have hprod_u : (∏ r : Fin n, u r) = q ^ (∑ r : Fin n, q' r) := hprod_zpow q'
        have hprod_v : (∏ s : Fin n, v s) = q ^ (-(∑ s : Fin n, p' s)) := by
          rw [hprod_zpow (fun s => -p' s), Finset.sum_neg_distrib]
        rw [hprod_u, hprod_v]
        have hodd_neg : (-1 : ℝ) ^ n = -1 := Odd.neg_one_pow hn
        have heven_n1 : Even (n - 1) := by rcases hn with ⟨m, rfl⟩; exact ⟨m, by omega⟩
        have hT_pow : (1 - q⁻¹) ^ (n - 1) = q ^ (-(n - 1 : ℤ)) * (1 - q) ^ (n - 1) := by
          have h1 : 1 - q⁻¹ = (-q⁻¹) * (1 - q) := by field_simp [hq0]; ring
          rw [h1, mul_pow, neg_eq_neg_one_mul, mul_pow, heven_n1.neg_one_pow, one_mul,
            inv_pow, ← zpow_natCast, ← zpow_neg]
          congr 1; rw [Nat.cast_sub (by omega : 1 ≤ n)]; simp
        rw [hodd_neg, hT_pow]
        have h1q_pow : (1 - q)⁻¹ ^ n * (1 - q) ^ (n - 1) * (1 - q) = 1 := by
          have hn_eq : n = (n - 1) + 1 := by omega
          conv_lhs => enter [1, 1, 2]; rw [hn_eq]
          rw [pow_succ, inv_pow]
          field_simp [h1q]
        have hq_exp : q ^ (∑ r : Fin n, q' r) * q ^ (-(∑ s : Fin n, p' s)) * q ^ (-(n - 1 : ℤ)) =
            q ^ ((1 - 3 * (n : ℤ)) / 2) := by
          rw [← zpow_add₀ hq0, ← zpow_add₀ hq0]
          congr 1
          have hsub : (∑ r : Fin n, q' r) + -(∑ s : Fin n, p' s) = -((n + 1 : ℤ) / 2) := by
            rw [← sub_eq_add_neg]; exact hsum_qp
          rw [hsub]
          rcases hn with ⟨m, hm⟩
          have : (n : ℤ) = 2 * (m : ℤ) + 1 := by exact_mod_cast hm
          omega
        calc (1 - q)⁻¹ ^ n * (-1 * (q ^ (∑ r : Fin n, q' r) * (q ^ (-(n - 1 : ℤ)) * (1 - q) ^ (n - 1)) *
                q ^ (-(∑ s : Fin n, p' s))) * (1 - q))
            = -((1 - q)⁻¹ ^ n * (1 - q) ^ (n - 1) * (1 - q)) *
                (q ^ (∑ r : Fin n, q' r) * q ^ (-(∑ s : Fin n, p' s)) * q ^ (-(n - 1 : ℤ))) := by ring
          _ = -(q ^ ((1 - 3 * (n : ℤ)) / 2)) := by rw [h1q_pow, hq_exp]; ring
      rw [hM_det, hA_det]; ring
    · -- a + 1 not coprime to n
      have hjac : jacobiSym (a * (a + 1)) n = 0 := by
        rw [jacobiSym.mul_left]
        have : jacobiSym (a + 1) n = 0 := by
          rw [jacobiSym.eq_zero_iff]
          exact ⟨Nat.ne_of_gt hn_pos, fun h => hcop2 (Int.isCoprime_iff_gcd_eq_one.mpr h)⟩
        rw [this, mul_zero]
      rw [hjac, Int.cast_zero, neg_zero, zero_mul]
      exact det_floor_zero_of_not_coprime_right hn hcop2 hq0 hq1
  · -- a not coprime to n
    have hjac : jacobiSym (a * (a + 1)) n = 0 := by
      rw [jacobiSym.mul_left]
      have : jacobiSym a n = 0 := by
        rw [jacobiSym.eq_zero_iff]
        exact ⟨Nat.ne_of_gt hn_pos, fun h => hcop1 (Int.isCoprime_iff_gcd_eq_one.mpr h)⟩
      rw [this, zero_mul]
    rw [hjac, Int.cast_zero, neg_zero, zero_mul]
    exact det_floor_zero_of_not_coprime_left hn hcop1 hq0 hq1

private theorem main_proof :
    ∀ (a : ℤ) (n : ℕ), Odd n → ∀ q : ℝ, q ≠ 0 → q ≠ 1 →
      (Matrix.of fun j k : Fin n =>
          qint q ((a * (j + 1 : ℤ) - (a + 1) * (k + 1 : ℤ)) / n)).det =
        -(jacobiSym (a * (a + 1)) n : ℝ) * q ^ ((1 - 3 * (n : ℤ)) / 2) ∧
      (Matrix.of fun j k : Fin n =>
          qint q (-((-((a + 1) * (j + 1 : ℤ) - a * (k + 1 : ℤ))) / n))).det =
        (jacobiSym (a * (a + 1)) n : ℝ) * q ^ (((n : ℤ) - 1) / 2) := by
  intro a n hn q hq0 hq1
  refine ⟨det_floor_main a n hn q hq0 hq1, ?_⟩
  -- Part 2 follows from Part 1 at q⁻¹ via transpose and qint q (-m) = -q⁻¹ * qint q⁻¹ m
  have hqi0 : q⁻¹ ≠ 0 := inv_ne_zero hq0
  have hqi1 : q⁻¹ ≠ 1 := fun h => hq1 (inv_eq_one.mp h)
  have hM2 : (Matrix.of fun j k : Fin n =>
      qint q (-((-((a + 1) * (j + 1 : ℤ) - a * (k + 1 : ℤ))) / n))) =
      (-q⁻¹) • (Matrix.of fun k j : Fin n =>
        qint q⁻¹ ((a * (k + 1 : ℤ) - (a + 1) * (j + 1 : ℤ)) / n))ᵀ := by
    ext j k
    simp only [Matrix.smul_apply, Matrix.transpose_apply, Matrix.of_apply, smul_eq_mul]
    have hneg : -((a + 1) * (j + 1 : ℤ) - a * (k + 1 : ℤ)) = a * (k + 1 : ℤ) - (a + 1) * (j + 1 : ℤ) := by ring
    rw [hneg]
    unfold qint
    rw [zpow_neg, inv_zpow]
    have h1q : 1 - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    have h1qi : 1 - q⁻¹ ≠ 0 := sub_ne_zero.mpr hqi1.symm
    field_simp [hq0, h1q, h1qi]; ring
  rw [hM2, Matrix.det_smul, Fintype.card_fin, Matrix.det_transpose, det_floor_main a n hn q⁻¹ hqi0 hqi1]
  rw [neg_eq_neg_one_mul, mul_pow, Odd.neg_one_pow hn, inv_pow, ← zpow_natCast, ← zpow_neg, inv_zpow,
    ← zpow_neg]
  have hexp : -(n : ℤ) + -((1 - 3 * (n : ℤ)) / 2) = ((n : ℤ) - 1) / 2 := by
    rcases hn with ⟨m, rfl⟩; omega
  calc -1 * q ^ (-(n : ℤ)) * (-(jacobiSym (a * (a + 1)) n : ℝ) * q ^ (-((1 - 3 * (n : ℤ)) / 2)))
      = (jacobiSym (a * (a + 1)) n : ℝ) * (q ^ (-(n : ℤ)) * q ^ (-((1 - 3 * (n : ℤ)) / 2))) := by ring
    _ = (jacobiSym (a * (a + 1)) n : ℝ) * q ^ (((n : ℤ) - 1) / 2) := by
        rw [← zpow_add₀ hq0, hexp]

end OMA.S_mo_404733_Proof

theorem OMA.solution : type_of% @OMA.S_mo_404733.main :=
  OMA.S_mo_404733_Proof.main_proof
