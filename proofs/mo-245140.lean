import OMAStatements.S_mo_245140
import Mathlib

namespace OMA.P245140
open Matrix Finset OMA.S_mo_245140 Fin.NatCast

variable {n : ℕ} [NeZero n]

theorem wmul (w : Fin n → ℂ) {k : Type*} (M : Matrix (Fin n) k ℂ) (i : Fin n) (j : k) :
    (weighted w * M) i j = w (i - 1) * M (i - 1) j := by
  simp only [mul_apply, weighted]
  rw [Finset.sum_eq_single (i - 1)]
  · simp
  · intro l _ hl
    have : ¬ i = l + 1 := by
      intro h; apply hl; rw [h]; simp
    simp [this]
  · simp

theorem mulw (z : Fin n → ℂ) {k : Type*} (M : Matrix k (Fin n) ℂ) (i : k) (j : Fin n) :
    (M * weighted z) i j = M i (j + 1) * z j := by
  simp only [mul_apply, weighted]
  rw [Finset.sum_eq_single (j + 1)]
  · simp
  · intro l _ hl
    simp [hl]
  · simp

theorem wmulVec (w : Fin n → ℂ) (v : Fin n → ℂ) (i : Fin n) :
    (weighted w *ᵥ v) i = w (i - 1) * v (i - 1) := by
  simp only [mulVec, dotProduct, weighted]
  rw [Finset.sum_eq_single (i - 1)]
  · simp
  · intro l _ hl
    have : ¬ i = l + 1 := by
      intro h; apply hl; rw [h]; simp
    simp [this]
  · simp

/-- Powers of the weighted cyclic shift. -/
theorem wpow (w : Fin n → ℂ) (k : ℕ) (i j : Fin n) :
    (weighted w ^ k) i j =
      if j = i - (k : Fin n) then ∏ t ∈ range k, w (i - 1 - (t : Fin n)) else 0 := by
  induction k generalizing i j with
  | zero => simp [one_apply, eq_comm]
  | succ k ih =>
    rw [pow_succ', wmul, ih]
    have e1 : i - 1 - (k : Fin n) = i - ((k + 1 : ℕ) : Fin n) := by push_cast; abel
    rw [e1]
    split_ifs with h
    · rw [prod_range_succ']
      simp only [Nat.cast_zero, sub_zero]
      rw [mul_comm]
      congr 1
      apply prod_congr rfl
      intro t _
      congr 1; push_cast; abel
    · simp

theorem prod_cycle (w : Fin n → ℂ) (i : Fin n) :
    ∏ t ∈ range n, w (i - 1 - (t : Fin n)) = ∏ j, w j := by
  rw [← Fin.prod_univ_eq_prod_range (fun t => w (i - 1 - (t : Fin n)))]
  simp only [Fin.cast_val_eq_self]
  exact Fintype.prod_equiv (Equiv.subLeft (i - 1)) _ _ (fun _ => rfl)

theorem wpow_n (w : Fin n → ℂ) : weighted w ^ n = (∏ j, w j) • (1 : Matrix (Fin n) (Fin n) ℂ) := by
  ext i j
  rw [wpow, prod_cycle]
  simp [one_apply, eq_comm]


theorem w_zero {k : ℕ} [NeZero k] : weighted (fun _ : Fin k => (0 : ℂ)) = 0 := by
  ext i j; simp [weighted]

/-- Part 2: agreement on the queried entries gives the same output. -/
theorem access_agree {m k : ℕ} (T : Access m k) (X Y : Mat m k)
    (h : ∀ p ∈ T.queries X, X p.1 p.2 = Y p.1 p.2) : T.output X = T.output Y := by
  induction T with
  | stop v => rfl
  | read i j br ih =>
    simp only [Access.queries, List.mem_cons] at h
    have hij : X i j = Y i j := h (i, j) (Or.inl rfl)
    simp only [Access.output]
    rw [← hij]
    apply ih
    intro p hp; exact h p (Or.inr hp)

theorem part2 {m k : ℕ} (T : Access m k)
    (hT : ∀ X : Mat m k, T.output X = X *ᵥ (fun _ => 1)) : m * k ≤ (T.queries 0).length := by
  classical
  by_contra hlt
  push Not at hlt
  have hcard : (T.queries 0).toFinset.card < (Finset.univ : Finset (Fin m × Fin k)).card := by
    rw [Finset.card_univ, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]
    exact lt_of_le_of_lt (List.toFinset_card_le _) hlt
  obtain ⟨q, -, hq⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard
  rw [List.mem_toFinset] at hq
  let Y : Mat m k := fun a b => if (a, b) = q then 1 else 0
  have hag : T.output 0 = T.output Y := by
    apply access_agree
    intro p hp
    have : p ≠ q := fun e => hq (e ▸ hp)
    simp [Y, this]
  rw [hT, hT] at hag
  have := congrFun hag q.1
  simp [Y, mulVec, dotProduct, Prod.ext_iff] at this

/-- Column relation from the displacement equation. -/
theorem colrel {m : ℕ} [NeZero m] (w : Fin m → ℂ) (z : Fin n → ℂ) (X F : Mat m n)
    (hF : weighted w * X - X * weighted z = F) (j : Fin n) :
    weighted w *ᵥ OMA.S_mo_245140.col X j - z j • OMA.S_mo_245140.col X (j + 1) = OMA.S_mo_245140.col F j := by
  ext i
  have := congrFun (congrFun hF i) j
  simp only [Matrix.sub_apply, wmul, mulw] at this
  simp only [Pi.sub_apply, wmulVec, OMA.S_mo_245140.col, Pi.smul_apply, smul_eq_mul]
  rw [← this]; ring

theorem part6 {m : ℕ} [NeZero m] (w : Fin m → ℂ) (z : Fin n → ℂ) (X F : Mat m n)
    (hF : weighted w * X - X * weighted z = F) (k : ℕ) :
    arcWeight z 0 k • OMA.S_mo_245140.col X (k : Fin n) =
      (weighted w ^ k) *ᵥ OMA.S_mo_245140.col X 0 -
      ∑ j ∈ Finset.range k, arcWeight z 0 j • ((weighted w ^ (k - 1 - j)) *ᵥ OMA.S_mo_245140.col F (j : Fin n)) := by
  induction k with
  | zero => simp [arcWeight]
  | succ k ih =>
    have ha : arcWeight z 0 (k + 1) = arcWeight z 0 k * z (k : Fin n) := by
      simp [arcWeight, Finset.prod_range_succ]
    have hc := colrel w z X F hF (k : Fin n)
    have hcol : z (k : Fin n) • OMA.S_mo_245140.col X ((k + 1 : ℕ) : Fin n) =
        weighted w *ᵥ OMA.S_mo_245140.col X (k : Fin n) - OMA.S_mo_245140.col F (k : Fin n) := by
      rw [← hc]; push_cast; abel
    rw [ha, mul_smul, hcol, smul_sub, ← mulVec_smul, ih, Finset.sum_range_succ,
      mulVec_sub, mulVec_sum, pow_succ', ← mulVec_mulVec]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mulVec, mulVec_smul]
    have : ∀ j ∈ Finset.range k, arcWeight z 0 j • (weighted w *ᵥ (weighted w ^ (k - 1 - j) *ᵥ OMA.S_mo_245140.col F (j : Fin n)))
        = arcWeight z 0 j • (weighted w ^ (k - j) *ᵥ OMA.S_mo_245140.col F (j : Fin n)) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [mulVec_mulVec, ← pow_succ']
      congr 3; omega
    rw [Finset.sum_congr rfl this]
    abel

theorem part5 {m : ℕ} [NeZero m] (w : Fin m → ℂ) (z : Fin n → ℂ) (X F : Mat m n)
    (side : Fin n → Fin m → ℂ) (hF : weighted w * X - X * weighted z = F)
    (h0 : side 0 = OMA.S_mo_245140.col X 0) (hs : ∀ j : Fin n, z j = 0 → side (j + 1) = OMA.S_mo_245140.col X (j + 1)) (k : ℕ) :
    columnFrom (weighted w) z F side k = OMA.S_mo_245140.col X (k : Fin n) := by
  induction k with
  | zero => simpa [columnFrom] using h0
  | succ k ih =>
    simp only [columnFrom]
    split_ifs with hz
    · have := hs _ hz; push_cast; exact this
    · rw [ih]
      have hc := colrel w z X F hF (k : Fin n)
      have : weighted w *ᵥ OMA.S_mo_245140.col X (k : Fin n) - OMA.S_mo_245140.col F (k : Fin n) = z (k : Fin n) • OMA.S_mo_245140.col X ((k : Fin n) + 1) := by
        rw [← hc]; abel
      rw [this, smul_smul, inv_mul_cancel₀ hz, one_smul]; push_cast; rfl


theorem telescope {m : ℕ} (A : Mat m m) (X : Mat m n) (B : Mat n n) (k : ℕ) :
    A ^ k * X - X * B ^ k = ∑ j ∈ Finset.range k, A ^ (k - 1 - j) * (A * X - X * B) * B ^ j := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ]
    have e : ∀ j ∈ Finset.range k, A ^ (k + 1 - 1 - j) * (A * X - X * B) * B ^ j
        = A * (A ^ (k - 1 - j) * (A * X - X * B) * B ^ j) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, ← pow_succ']
      congr 3; omega
    rw [Finset.sum_congr rfl e, ← Matrix.mul_sum, ← ih]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, Matrix.one_mul]
    rw [pow_succ' A, pow_succ' B, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_assoc, Matrix.mul_assoc,
      Matrix.mul_assoc]
    abel

theorem cyc_pow {m : ℕ} [NeZero m] (w : Fin m → ℂ) :
    (weighted w ^ n) ^ (m / m.gcd n) = (∏ i, w i) ^ (n / m.gcd n) • (1 : Mat m m) := by
  rw [← pow_mul]
  have hg1 : m.gcd n ∣ m := Nat.gcd_dvd_left m n
  have hg2 : m.gcd n ∣ n := Nat.gcd_dvd_right m n
  have e : n * (m / m.gcd n) = m * (n / m.gcd n) := by
    rw [← Nat.mul_div_assoc _ hg1, ← Nat.mul_div_assoc _ hg2, mul_comm]
  rw [e, pow_mul, wpow_n, smul_pow, one_pow]

theorem resolvent_inv {m : ℕ} (C : Mat m m) (β γ : ℂ) (h : ℕ) (hC : C ^ h = γ • 1)
    (hne : γ - β ^ h ≠ 0) : resolventPoly C β γ h * (C - β • 1) = 1 := by
  have hcomm : Commute C (β • (1 : Mat m m)) := (Commute.one_right C).smul_right β
  have := hcomm.geom_sum₂_mul h
  have hs : ∑ i ∈ Finset.range h, C ^ i * (β • (1 : Mat m m)) ^ (h - 1 - i)
      = ∑ j ∈ Finset.range h, β ^ (h - 1 - j) • C ^ j := by
    apply Finset.sum_congr rfl; intro j _
    rw [smul_pow, one_pow, Matrix.mul_smul, Matrix.mul_one]
  rw [hs, hC, smul_pow, one_pow, ← sub_smul] at this
  unfold resolventPoly
  rw [Matrix.smul_mul, this, smul_smul, inv_mul_cancel₀ hne, one_smul]

theorem part4 {m : ℕ} [NeZero m] (w : Fin m → ℂ) (z : Fin n → ℂ) (r : ℕ) (g : Fin r → Fin m → ℂ)
    (f : Fin r → Fin n → ℂ) (X : Mat m n) (x : Fin n → ℂ)
    (hX : weighted w * X - X * weighted z = ∑ l, Matrix.vecMulVec (g l) (f l))
    (hne : (∏ i, w i) ^ (n / m.gcd n) - (∏ j, z j) ^ (m / m.gcd n) ≠ 0) :
    X *ᵥ x = resolventPoly (weighted w ^ n) (∏ j, z j) ((∏ i, w i) ^ (n / m.gcd n)) (m / m.gcd n) *ᵥ
      (∑ j ∈ Finset.range n, ∑ l, ((f l) ⬝ᵥ ((weighted z ^ j) *ᵥ x)) •
        ((weighted w ^ (n - 1 - j)) *ᵥ g l)) := by
  have hR := resolvent_inv _ (∏ j, z j) _ _ (cyc_pow w) hne
  have htel := telescope (weighted w) X (weighted z) n
  rw [wpow_n z, hX] at htel
  have hCX : (weighted w ^ n - (∏ j, z j) • (1 : Mat m m)) * X
      = ∑ j ∈ Finset.range n, weighted w ^ (n - 1 - j) * (∑ l, Matrix.vecMulVec (g l) (f l)) *
          weighted z ^ j := by
    rw [← htel, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_one]
  calc X *ᵥ x = (resolventPoly (weighted w ^ n) (∏ j, z j) ((∏ i, w i) ^ (n / m.gcd n)) (m / m.gcd n)
        * (weighted w ^ n - (∏ j, z j) • (1 : Mat m m)) * X) *ᵥ x := by rw [hR, Matrix.one_mul]
    _ = _ := by
      rw [Matrix.mul_assoc, ← mulVec_mulVec, hCX]
      congr 1
      rw [Matrix.sum_mulVec]
      apply Finset.sum_congr rfl
      intro j _
      rw [Matrix.mul_sum, Matrix.sum_mul, Matrix.sum_mulVec]
      apply Finset.sum_congr rfl
      intro l _
      rw [← mulVec_mulVec, ← mulVec_mulVec, vecMulVec_mulVec, op_smul_eq_smul, mulVec_smul]


/-- Eigenvector of the weighted cyclic shift. -/
noncomputable def ev {m : ℕ} [NeZero m] (w : Fin m → ℂ) (l : ℂ) (i : Fin m) : ℂ :=
  (∏ t ∈ Finset.range i.val, w (t : Fin m)) / l ^ i.val

theorem ev_eig {m : ℕ} [NeZero m] (w : Fin m → ℂ) (l : ℂ) (hl : l ^ m = ∏ j, w j) (hl0 : l ≠ 0) :
    weighted w *ᵥ ev w l = l • ev w l := by
  obtain ⟨M, rfl⟩ : ∃ M, m = M + 1 := ⟨m - 1, (Nat.succ_pred_eq_of_pos (NeZero.pos m)).symm⟩
  ext i
  rw [wmulVec, Pi.smul_apply, smul_eq_mul]
  by_cases hi : i = 0
  · subst hi
    have hv : ((0 : Fin (M + 1)) - 1).val = M := by rw [Fin.coe_sub_one]; simp
    have hw : ((0 : Fin (M + 1)) - 1) = ((M : ℕ) : Fin (M + 1)) := by
      apply Fin.ext; rw [hv, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    have hP : ∏ j, w j = (∏ t ∈ Finset.range M, w (t : Fin (M + 1))) * w (M : Fin (M + 1)) := by
      rw [← Finset.prod_range_succ (fun t => w (t : Fin (M + 1))),
        ← Fin.prod_univ_eq_prod_range (fun t => w (t : Fin (M + 1)))]
      simp only [Fin.cast_val_eq_self]
    unfold ev
    rw [hv, hw]
    simp only [Fin.val_zero, Finset.range_zero, Finset.prod_empty, pow_zero, div_one, mul_one]
    rw [← hl, pow_succ] at hP
    field_simp
    linear_combination -hP
  · obtain ⟨a, ha⟩ : ∃ a, i.val = a + 1 := ⟨i.val - 1, by
      have : i.val ≠ 0 := fun h => hi (Fin.ext h); omega⟩
    have hv : (i - 1).val = a := by rw [Fin.coe_sub_one, if_neg hi]; omega
    have hw : (i - 1) = ((a : ℕ) : Fin (M + 1)) := by
      apply Fin.ext; rw [hv, Fin.val_natCast, Nat.mod_eq_of_lt (by omega)]
    unfold ev
    rw [hv, ha, Finset.prod_range_succ, ← hw]
    field_simp
    ring

theorem ev_ne {m : ℕ} [NeZero m] (w : Fin m → ℂ) (l : ℂ) : ev w l ≠ 0 := by
  intro h
  have := congrFun h 0
  simp [ev] at this

theorem pow_mulVec_eig {m : ℕ} (A : Mat m m) (v : Fin m → ℂ) (l : ℂ) (h : A *ᵥ v = l • v) (k : ℕ) :
    (A ^ k) *ᵥ v = l ^ k • v := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ', ← mulVec_mulVec, ih, mulVec_smul, h, smul_smul, pow_succ, mul_comm]

theorem root_exists (m : ℕ) [NeZero m] (P β : ℂ) (hP : P ≠ 0)
    (hβ : β ^ (m / m.gcd n) = P ^ (n / m.gcd n)) : ∃ l : ℂ, l ^ m = P ∧ l ^ n = β := by
  have hm := NeZero.pos m
  have hn := NeZero.pos n
  obtain ⟨l0, hl0⟩ := IsAlgClosed.exists_pow_nat_eq P hm
  have hl00 : l0 ≠ 0 := by rintro rfl; simp [zero_pow hm.ne'] at hl0; exact hP hl0.symm
  set g := m.gcd n
  have hg : 0 < g := Nat.gcd_pos_of_pos_left n hm
  have hgm : g ∣ m := Nat.gcd_dvd_left m n
  have hgn : g ∣ n := Nat.gcd_dvd_right m n
  have hh : 0 < m / g := Nat.div_pos (Nat.le_of_dvd hm hgm) hg
  haveI : NeZero (m / g) := ⟨hh.ne'⟩
  -- ζ := β / l0^n is an (m/g)-th root of unity
  set ζ := β / l0 ^ n
  have hζ : ζ ^ (m / g) = 1 := by
    have e : (l0 ^ n) ^ (m / g) = P ^ (n / g) := by
      rw [← pow_mul, ← hl0, ← pow_mul]
      congr 1
      rw [← Nat.mul_div_assoc _ hgm, ← Nat.mul_div_assoc _ hgn, mul_comm]
    rw [div_pow, e, ← hβ, div_self (pow_ne_zero _ (by
      intro h0; rw [h0, zero_pow hh.ne'] at hβ; exact pow_ne_zero _ hP hβ.symm))]
  have hprim := Complex.isPrimitiveRoot_exp m hm.ne'
  set ω0 := Complex.exp (2 * Real.pi * Complex.I / m)
  have hp2 : IsPrimitiveRoot ((ω0 ^ g) ^ (n / g)) (m / g) :=
    (hprim.pow_of_dvd hg.ne' hgm).pow_of_coprime _ (Nat.coprime_div_gcd_div_gcd hg).symm
  obtain ⟨k, -, hk⟩ := hp2.eq_pow_of_pow_eq_one hζ
  refine ⟨l0 * ω0 ^ k, ?_, ?_⟩
  · rw [mul_pow, hl0, ← pow_mul, mul_comm k m, pow_mul, hprim.pow_eq_one, one_pow, mul_one]
  · rw [← pow_mul, ← pow_mul, ← mul_assoc, Nat.mul_div_cancel' hgn] at hk
    rw [mul_pow, ← pow_mul, mul_comm k n, hk]
    simp only [ζ]
    field_simp

theorem part3 {m : ℕ} [NeZero m] (w : Fin m → ℂ) (z : Fin n → ℂ) :
    IsUnit (weighted w ^ n - (∏ j, z j) • (1 : Mat m m)).det ↔
      (∏ i, w i) ^ (n / m.gcd n) - (∏ j, z j) ^ (m / m.gcd n) ≠ 0 := by
  constructor
  · intro hu hγ
    have hγ' : (∏ j, z j) ^ (m / m.gcd n) = (∏ i, w i) ^ (n / m.gcd n) := (sub_eq_zero.mp hγ).symm
    apply hu.ne_zero
    rw [← exists_mulVec_eq_zero_iff]
    by_cases hP : ∏ i, w i = 0
    · have hm := NeZero.pos m
      have hn := NeZero.pos n
      have hdn : 0 < n / m.gcd n :=
        Nat.div_pos (Nat.gcd_le_right m hn) (Nat.gcd_pos_of_pos_left n hm)
      have hdm : 0 < m / m.gcd n :=
        Nat.div_pos (Nat.le_of_dvd hm (Nat.gcd_dvd_left m n)) (Nat.gcd_pos_of_pos_left n hm)
      rw [hP, zero_pow hdn.ne'] at hγ'
      have hβ : ∏ j, z j = 0 := pow_eq_zero_iff hdm.ne' |>.mp hγ'
      rw [hβ, zero_smul, sub_zero, exists_mulVec_eq_zero_iff]
      have h1 : (weighted w ^ n).det ^ m = 0 := by
        rw [← det_pow, ← pow_mul, mul_comm, pow_mul, wpow_n, hP, zero_smul, zero_pow hn.ne',
          det_zero]
      exact pow_eq_zero_iff hm.ne' |>.mp h1
    · obtain ⟨l, hlm, hln⟩ := root_exists m (∏ i, w i) (∏ j, z j) hP hγ'
      have hl0 : l ≠ 0 := by rintro rfl; rw [zero_pow (NeZero.pos m).ne'] at hlm; exact hP hlm.symm
      refine ⟨ev w l, ev_ne w l, ?_⟩
      rw [sub_mulVec, pow_mulVec_eig _ _ _ (ev_eig w l hlm hl0), hln, smul_mulVec, one_mulVec,
        sub_self]
  · intro hne
    exact isUnit_det_of_left_inverse (resolvent_inv _ _ _ _ (cyc_pow w) hne)

end OMA.P245140

open OMA.P245140 Fin.NatCast in
theorem OMA.solution : type_of% @OMA.S_mo_245140.main := by
  intro m n _ _
  refine ⟨fun X => by rw [w_zero, w_zero]; simp,
    fun T hT => part2 T (fun X => hT X (by rw [w_zero, w_zero]; simp)), fun w z => ?_⟩
  intro A B β γ h
  exact ⟨part3 w z, fun r g f X x hX hne => part4 w z r g f X x hX hne,
    fun X F side hF h0 hs k => part5 w z X F side hF h0 hs k,
    fun X F hF k => part6 w z X F hF k⟩
