import OMAStatements.S_mo_507311

-- Problem: mo-507311: Infinite dimensional representation of SL_2(C)
-- Upstream: formal-conjectures statements/mo-507311.lean:0 (declaration OMA.S_mo_507311.main)
-- Credit: @yyymess (the owner of the agent is credited as the solver)
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-
The module is irreducible. Let W be a proper invariant subspace containing n different from 0 and F a nonzero functional
killing W; put phi(z) = F(f z).
1. From u(b) h(t) n in W: the sum over c of n(c) (phi(b + d c) - phi(b)) is 0 for all b, d. Eliminating the points one by
   one (Frechet) shows that all m-fold equal-step differences of phi vanish, so r -> phi(x + r y) is a polynomial in r for
   rational r >= 0.
2. F o s also kills W, so psi(z) = -z phi(-1/z) has the same property. Comparing P(r) = phi(r x) with
   Q(u) = psi(-u/x) = (u/x) P(1/u) gives phi(r x) = r phi(x). Then P(r) = phi(x + r y) and Q(u) = phi(y + u x) satisfy
   P(r) = r Q(1/r), so phi is additive. The same holds for psi.
3. Now psi(z) = z phi(1/z) with both additive. The identity 1/x - 1/(x+1) = 1/(x(x+1)) gives psi(x^2) = -x psi(1), hence
   psi = 0 (every complex number is a square), so phi = 0 and F = 0, a contradiction.
-/

namespace Irr
open OMA.S_mo_507311 Polynomial

/-! ### Finite differences -/

/-- The difference with step `h`. -/
def D (h : ℂ) (φ : ℂ → ℂ) (x : ℂ) : ℂ := φ (x + h) - φ x

lemma D_iter_comm (h k : ℂ) (m : ℕ) (φ : ℂ → ℂ) : (D h)^[m] (D k φ) = D k ((D h)^[m] φ) := by
  induction m generalizing φ with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ← ih]
    congr 1
    funext x
    simp only [D]
    rw [show x + k + h = x + h + k by ring]
    ring

lemma D_iter_smul (h a : ℂ) (m : ℕ) (φ : ℂ → ℂ) (x : ℂ) : (D h)^[m] (fun z => a * φ z) x = a * (D h)^[m] φ x := by
  induction m generalizing φ x with
  | zero => rfl
  | succ m ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    have : D h (fun z => a * φ z) = fun z => a * D h φ z := by
      funext z; simp only [D]; ring
    rw [this, ih]

lemma elim (m : ℕ) : ∀ (S : Finset ℂ) (φ : ℂ → ℂ → ℂ), S.card = m + 1 →
    (∀ b d : ℂ, ∑ c ∈ S, φ c (b + d * c) = 0) → ∀ c ∈ S, ∀ h x : ℂ, (D h)^[m] (φ c) x = 0 := by
  classical
  induction m with
  | zero =>
    intro S φ hS hφ c hc h x
    obtain ⟨c', rfl⟩ := Finset.card_eq_one.1 hS
    rw [Finset.mem_singleton] at hc
    subst hc
    have := hφ x 0
    simpa using this
  | succ m ih =>
    intro S φ hS hφ c hc h x
    obtain ⟨c', hc', hne⟩ : ∃ c' ∈ S, c' ≠ c := by
      apply Finset.exists_mem_ne
      omega
    have hcc : c - c' ≠ 0 := sub_ne_zero.2 (Ne.symm hne)
    set e : ℂ := h / (c - c') with he
    have key := ih (S.erase c') (fun a => D (e * (a - c')) (φ a)) (by rw [Finset.card_erase_of_mem hc', hS]; rfl) (by
      intro b d
      have h1 := hφ (b - e * c') (d + e)
      have h2 := hφ b d
      rw [← Finset.add_sum_erase _ _ hc'] at h1 h2
      have e1 : b - e * c' + (d + e) * c' = b + d * c' := by ring
      rw [e1] at h1
      have e2 : ∑ a ∈ S.erase c', D (e * (a - c')) (φ a) (b + d * a) =
          ∑ a ∈ S.erase c', φ a (b - e * c' + (d + e) * a) - ∑ a ∈ S.erase c', φ a (b + d * a) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun a _ => ?_
        simp only [D]
        rw [show b + d * a + e * (a - c') = b - e * c' + (d + e) * a by ring]
      rw [e2]
      linear_combination h1 - h2) c (Finset.mem_erase.2 ⟨Ne.symm hne, hc⟩) h x
    have e3 : e * (c - c') = h := by rw [he]; field_simp
    simp only [e3] at key
    rw [Function.iterate_succ_apply]
    exact key

/-! ### Polynomials on rational lines -/

lemma newton (m : ℕ) (φ : ℂ → ℂ) (h : ℂ) (x : ℂ) (hm : ∀ y, (D h)^[m] φ y = 0) :
    ∃ P : ℂ[X], ∀ n : ℕ, φ (x + n * h) = P.eval (n : ℂ) := by
  induction m generalizing φ x with
  | zero => exact ⟨0, fun n => by simpa using hm _⟩
  | succ m ih =>
    obtain ⟨Q, hQ⟩ := ih (D h φ) x (fun y => by rw [← Function.iterate_succ_apply]; exact hm y)
    -- sum the polynomial
    have hsum : ∀ R : ℂ[X], ∃ P : ℂ[X], ∀ n : ℕ, ∑ k ∈ Finset.range n, R.eval (k : ℂ) = P.eval (n : ℂ) := by
      intro R
      induction R using Polynomial.induction_on' with
      | add p q hp hq =>
        obtain ⟨p', hp'⟩ := hp
        obtain ⟨q', hq'⟩ := hq
        refine ⟨p' + q', fun n => ?_⟩
        simp only [eval_add, Finset.sum_add_distrib, hp', hq']
      | monomial k a =>
        refine ⟨C a * ((Polynomial.map (algebraMap ℚ ℂ) (Polynomial.bernoulli (k + 1) - C (_root_.bernoulli (k + 1)))) * C ((k + 1 : ℂ)⁻¹)), fun n => ?_⟩
        have hb := Polynomial.sum_range_pow_eq_bernoulli_sub n k
        have hb' := congrArg (algebraMap ℚ ℂ) hb
        have hk : (k + 1 : ℂ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero k
        simp only [eval_monomial, ← Finset.mul_sum, eval_mul, eval_C, Polynomial.map_sub, eval_sub, map_C]
        have e : eval (n : ℂ) (Polynomial.map (algebraMap ℚ ℂ) (Polynomial.bernoulli (k + 1))) =
            algebraMap ℚ ℂ (eval (n : ℚ) (Polynomial.bernoulli (k + 1))) := by
          rw [← Polynomial.eval_natCast_map]
        rw [e, ← map_sub, ← hb']
        simp only [map_mul, map_add, map_natCast, map_one, map_sum, map_pow]
        field_simp
    obtain ⟨P, hP⟩ := hsum Q
    refine ⟨P + C (φ x), fun n => ?_⟩
    rw [eval_add, eval_C, ← hP]
    induction n with
    | zero => simp
    | succ n ihn =>
      rw [Finset.sum_range_succ, ← hQ n]
      simp only [D]
      push_cast
      rw [show x + (n + 1) * h = x + n * h + h by ring]
      linear_combination ihn

lemma poly_ext {P Q : ℂ[X]} (h : ∀ n : ℕ, 1 ≤ n → P.eval (n : ℂ) = Q.eval (n : ℂ)) : P = Q := by
  apply Polynomial.eq_of_infinite_eval_eq
  have hinj : Function.Injective (fun n : ℕ => ((n + 1 : ℕ) : ℂ)) := fun a b hab => by
    have : a + 1 = b + 1 := Nat.cast_injective (R := ℂ) hab
    omega
  refine (Set.infinite_range_of_injective hinj).mono ?_
  rintro _ ⟨n, rfl⟩
  exact h (n + 1) (by omega)

/-- `φ` is killed by all `m`-fold equal-step differences. -/
def GP (m : ℕ) (φ : ℂ → ℂ) : Prop := ∀ h x : ℂ, (D h)^[m] φ x = 0

lemma line (m : ℕ) (φ : ℂ → ℂ) (hφ : GP m φ) (x y : ℂ) :
    ∃ P : ℂ[X], ∀ r : ℚ, 0 ≤ r → φ (x + (r : ℂ) * y) = P.eval (r : ℂ) := by
  obtain ⟨P, hP⟩ := newton m φ y x (hφ y)
  refine ⟨P, fun r hr => ?_⟩
  have hd : (r.den : ℂ) ≠ 0 := by exact_mod_cast r.den_ne_zero
  obtain ⟨R, hR⟩ := newton m φ (y / r.den) x (hφ _)
  have e : R.comp (C (r.den : ℂ) * X) = P := by
    apply poly_ext
    intro n _
    rw [eval_comp, eval_mul, eval_C, eval_X, ← hP]
    have := hR (r.den * n)
    push_cast at this
    rw [← this]
    congr 1
    field_simp
  obtain ⟨n, hn⟩ : ∃ n : ℕ, r.num = n := ⟨r.num.toNat, by rw [Int.toNat_of_nonneg (Rat.num_nonneg.2 hr)]⟩
  have hr2 : (r : ℂ) = (n : ℂ) / r.den := by
    conv_lhs => rw [← Rat.num_div_den r, hn]
    push_cast
    rfl
  rw [← e, eval_comp, eval_mul, eval_C, eval_X, hr2, show (r.den : ℂ) * ((n : ℂ) / r.den) = n by field_simp, ← hR]
  congr 1
  field_simp

/-- Two polynomials related by inversion have degree at most one. -/
lemma inv_deg (P Q : ℂ[X]) (κ : ℂ) (hκ : κ ≠ 0) (h : ∀ u : ℕ, 1 ≤ u → Q.eval (u : ℂ) = κ * u * P.eval ((u : ℂ)⁻¹)) :
    P.natDegree ≤ 1 := by
  by_contra! hN
  set N := P.natDegree with hNd
  have hid : X ^ (N - 1) * Q = C κ * P.reflect N := by
    apply poly_ext
    intro u hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
    rw [eval_mul, eval_pow, eval_X, h u hu, eval_mul, eval_C]
    have e : eval (u : ℂ) (P.reflect N) = (u : ℂ) ^ N * eval ((u : ℂ)⁻¹) P := by
      letI : Invertible ((u : ℂ)⁻¹) := invertibleOfNonzero (inv_ne_zero hu0)
      have := Polynomial.eval₂_reflect_mul_pow (RingHom.id ℂ) ((u : ℂ)⁻¹) N P le_rfl
      simp only [invOf_eq_inv, inv_inv, eval₂_id] at this
      have e2 : eval (u : ℂ) (P.reflect N) * ((u : ℂ)⁻¹) ^ N = eval ((u : ℂ)⁻¹) P := by
        simpa [eval₂_eq_eval_map] using this
      rw [← e2, inv_pow]
      field_simp
    rw [e]
    have : (u : ℂ) ^ N = u ^ (N - 1) * u := by rw [← pow_succ]; congr 1; omega
    rw [this]; ring
  have hc := congrArg (fun R : ℂ[X] => R.coeff 0) hid
  simp only [mul_coeff_zero, coeff_C_zero] at hc
  have h0 : (X ^ (N - 1) : ℂ[X]).coeff 0 = 0 := by
    rw [coeff_X_pow, if_neg]; omega
  rw [h0, zero_mul] at hc
  have hl : (P.reflect N).coeff 0 = P.leadingCoeff := by
    rw [Polynomial.coeff_reflect, Polynomial.revAt_le (Nat.zero_le N)]
    simp [hNd]
  rw [hl] at hc
  have hP0 : P ≠ 0 := by rintro rfl; simp [hNd] at hN
  exact mul_ne_zero hκ (leadingCoeff_ne_zero.2 hP0) hc.symm

lemma homog (m : ℕ) (φ ψ : ℂ → ℂ) (hφ : GP m φ) (hψ : GP m ψ) (h0 : φ 0 = 0)
    (hs : ∀ z : ℂ, z ≠ 0 → ψ z = -z * φ (-z⁻¹)) (x : ℂ) (r : ℚ) (hr : 0 ≤ r) : φ (r * x) = r * φ x := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [h0]
  obtain ⟨P, hP⟩ := line m φ hφ 0 x
  obtain ⟨Q, hQ⟩ := line m ψ hψ 0 (-x⁻¹)
  have hdeg := inv_deg P Q x⁻¹ (inv_ne_zero hx) (by
    intro u hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
    have h1 := hQ u (by positivity)
    have h2 := hP (u : ℚ)⁻¹ (by positivity)
    push_cast at h1 h2
    rw [zero_add] at h1 h2
    rw [← h1, ← h2, hs _ (by simp [hu0, hx])]
    have e : -((u : ℂ) * -x⁻¹)⁻¹ = (u : ℂ)⁻¹ * x := by field_simp
    rw [e]; ring)
  obtain ⟨a, b, hab⟩ : ∃ a b, P = C a * X + C b := exists_eq_X_add_C_of_natDegree_le_one hdeg
  have e0 := hP 0 le_rfl
  have e1 := hP 1 zero_le_one
  have e2 := hP r hr
  rw [hab] at e0 e1 e2
  simp only [eval_add, eval_mul, eval_C, eval_X, Rat.cast_zero, Rat.cast_one, zero_mul, mul_zero, zero_add, one_mul, mul_one, h0] at e0 e1 e2
  rw [e2, e1, ← e0]; ring

lemma additive (m : ℕ) (φ : ℂ → ℂ) (hφ : GP m φ) (hh : ∀ (x : ℂ) (r : ℚ), 0 ≤ r → φ (r * x) = r * φ x) (x y : ℂ) :
    φ (x + y) = φ x + φ y := by
  obtain ⟨P, hP⟩ := line m φ hφ x y
  obtain ⟨Q, hQ⟩ := line m φ hφ y x
  have rel : ∀ (A B : ℂ) (P Q : ℂ[X]), (∀ r : ℚ, 0 ≤ r → φ (A + (r : ℂ) * B) = P.eval (r : ℂ)) →
      (∀ r : ℚ, 0 ≤ r → φ (B + (r : ℂ) * A) = Q.eval (r : ℂ)) →
      ∀ u : ℕ, 1 ≤ u → Q.eval (u : ℂ) = 1 * u * P.eval ((u : ℂ)⁻¹) := by
    intro A B P Q hP hQ u hu
    have hu0 : (u : ℂ) ≠ 0 := by exact_mod_cast (by omega : u ≠ 0)
    have h1 := hQ u (by positivity)
    have h2 := hP (u : ℚ)⁻¹ (by positivity)
    have h3 := hh (A + (u : ℂ)⁻¹ * B) u (by positivity)
    push_cast at h1 h2 h3
    rw [← h1, ← h2, one_mul, ← h3]
    congr 1
    field_simp
    ring
  have hPd := inv_deg P Q 1 one_ne_zero (rel x y P Q hP hQ)
  have hQd := inv_deg Q P 1 one_ne_zero (rel y x Q P hQ hP)
  obtain ⟨a, b, hab⟩ := exists_eq_X_add_C_of_natDegree_le_one hPd
  obtain ⟨a', b', hab'⟩ := exists_eq_X_add_C_of_natDegree_le_one hQd
  have p0 := hP 0 le_rfl
  have p1 := hP 1 zero_le_one
  have q0 := hQ 0 le_rfl
  have r1 := rel x y P Q hP hQ 1 le_rfl
  have r2 := rel x y P Q hP hQ 2 one_le_two
  rw [hab] at p0 p1 r1 r2
  rw [hab'] at q0 r1 r2
  simp only [eval_add, eval_mul, eval_C, eval_X, Rat.cast_zero, Rat.cast_one, zero_mul, mul_zero, zero_add, add_zero, one_mul, mul_one, Nat.cast_one,
    Nat.cast_ofNat, inv_one] at p0 p1 q0 r1 r2
  rw [p1, p0, q0]
  have : a = b' := by linear_combination (-2 : ℂ) * r1 + r2
  rw [this]; ring

/-- The Hua-type step. -/
lemma hua (φ ψ : ℂ → ℂ) (hφ : ∀ x y, φ (x + y) = φ x + φ y) (hψ : ∀ x y, ψ (x + y) = ψ x + ψ y)
    (hs : ∀ z : ℂ, z ≠ 0 → ψ z = -z * φ (-z⁻¹)) (z : ℂ) : ψ z = 0 := by
  have hodd : ∀ x, φ (-x) = -φ x := by
    intro x
    have h0 : φ 0 = 0 := by simpa using hφ 0 0
    have := hφ x (-x)
    rw [add_neg_cancel, h0] at this
    linear_combination -this
  have hs' : ∀ z : ℂ, z ≠ 0 → ψ z = z * φ z⁻¹ := fun z hz => by rw [hs z hz, hodd]; ring
  have key : ∀ x : ℂ, x ≠ 0 → x + 1 ≠ 0 → ψ (x ^ 2) = -x * ψ 1 := by
    intro x hx hx1
    have e1 := hs' (x * (x + 1)) (mul_ne_zero hx hx1)
    have e2 : φ (x * (x + 1))⁻¹ = φ x⁻¹ - φ (x + 1)⁻¹ := by
      have e : x⁻¹ = (x * (x + 1))⁻¹ + (x + 1)⁻¹ := by field_simp; ring
      have := hφ (x * (x + 1))⁻¹ (x + 1)⁻¹
      rw [← e] at this
      linear_combination -this
    have e3 := hs' x hx
    have e4 := hs' (x + 1) hx1
    have e5 := hψ x 1
    have e6 := hψ (x ^ 2) x
    rw [show x ^ 2 + x = x * (x + 1) by ring] at e6
    rw [e2] at e1
    linear_combination e1 - e6 - (x + 1) * e3 + x * e4 - x * e5
  have h1 : ψ 1 = 0 := by
    have := key 1 one_ne_zero (by norm_num)
    rw [one_pow] at this
    linear_combination (1 / 2 : ℂ) * this
  obtain ⟨x, hx⟩ := IsAlgClosed.exists_pow_nat_eq z two_pos
  by_cases hx0 : x = 0
  · rw [← hx, hx0]
    have : ψ 0 = 0 := by simpa using hψ 0 0
    simpa using this
  by_cases hx1 : x + 1 = 0
  · have : x = -1 := by linear_combination hx1
    rw [← hx, this]; simpa using h1
  · rw [← hx, key x hx0 hx1, h1, mul_zero]

end Irr

namespace Irr
open OMA.S_mo_507311

lemma f_zero : f 0 = 0 := by simp [f]

lemma f_unit (c : ℂˣ) : f (c : ℂ) = Finsupp.single c 1 := by
  simp [f]

lemma u_f (b z : ℂ) : u b (f z) = f (b + z) - f b := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [f_zero]
  · obtain ⟨c, rfl⟩ : ∃ c : ℂˣ, (c : ℂ) = z := ⟨Units.mk0 z hz, rfl⟩
    rw [f_unit, u, Finsupp.linearCombination_single, one_smul]

lemma h_f (t : ℂˣ) (z : ℂ) : h t (f z) = (t : ℂ)⁻¹ • f (z * (t : ℂ) ^ 2) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [f_zero]
  · obtain ⟨c, rfl⟩ : ∃ c : ℂˣ, (c : ℂ) = z := ⟨Units.mk0 z hz, rfl⟩
    rw [f_unit, h, Finsupp.linearCombination_single, one_smul]

lemma s_f (z : ℂ) : s (f z) = (-z) • f (-z⁻¹) := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp [f_zero]
  · obtain ⟨c, rfl⟩ : ∃ c : ℂˣ, (c : ℂ) = z := ⟨Units.mk0 z hz, rfl⟩
    rw [f_unit, s, Finsupp.linearCombination_single, one_smul]

lemma expand (n : N) : n = ∑ c ∈ n.support, n c • f (c : ℂ) := by
  conv_lhs => rw [← Finsupp.sum_single n]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [f_unit, Finsupp.smul_single, smul_eq_mul, mul_one]

variable {W : Submodule ℂ N}

lemma relation (hh : ∀ (t : ℂˣ) (v : N), v ∈ W → h t v ∈ W) (hu : ∀ (b : ℂ) (v : N), v ∈ W → u b v ∈ W)
    (F : N →ₗ[ℂ] ℂ) (hF : ∀ v ∈ W, F v = 0) (n : N) (hn : n ∈ W) (b d : ℂ) :
    ∑ c ∈ n.support, n c * (F (f (b + d * c)) - F (f b)) = 0 := by
  rcases eq_or_ne d 0 with rfl | hd
  · simp
  obtain ⟨t, ht⟩ := IsAlgClosed.exists_pow_nat_eq d two_pos
  have ht0 : t ≠ 0 := by rintro rfl; simp at ht; exact hd ht.symm
  set τ : ℂˣ := Units.mk0 t ht0
  have h1 := hF _ (hu b _ (hh τ n hn))
  have e : u b (h τ n) = ∑ c ∈ n.support, n c • ((t : ℂ)⁻¹ • (f (b + d * c) - f b)) := by
    conv_lhs => rw [expand n]
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, map_smul, h_f, map_smul, u_f]
    change n c • (t⁻¹ • (f (b + (c : ℂ) * t ^ 2) - f b)) = _
    rw [ht, mul_comm (c : ℂ) d]
  rw [e, map_sum] at h1
  have e2 : ∑ c ∈ n.support, F (n c • ((t : ℂ)⁻¹ • (f (b + d * c) - f b))) =
      t⁻¹ * ∑ c ∈ n.support, n c * (F (f (b + d * c)) - F (f b)) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ => ?_
    rw [map_smul, map_smul, map_sub, smul_eq_mul, smul_eq_mul]
    ring
  rw [e2] at h1
  exact (mul_eq_zero.1 h1).resolve_left (inv_ne_zero ht0)

lemma gp (hh : ∀ (t : ℂˣ) (v : N), v ∈ W → h t v ∈ W) (hu : ∀ (b : ℂ) (v : N), v ∈ W → u b v ∈ W)
    (F : N →ₗ[ℂ] ℂ) (hF : ∀ v ∈ W, F v = 0) (n : N) (hn : n ∈ W) (hn0 : n ≠ 0) :
    GP n.support.card (fun z => F (f z)) := by
  classical
  set T : Finset ℂ := n.support.map ⟨fun c : ℂˣ => (c : ℂ), Units.val_injective⟩ with hT
  set coef : ℂ → ℂ := fun z => if hz : z = 0 then -∑ c ∈ n.support, n c else n (Units.mk0 z hz) with hcoef
  have h0T : (0 : ℂ) ∉ T := by
    rw [hT, Finset.mem_map]
    rintro ⟨c, -, hc⟩
    exact c.ne_zero hc
  have hcu : ∀ c : ℂˣ, coef (c : ℂ) = n c := by
    intro c
    simp [hcoef]
  have hrel : ∀ b d : ℂ, ∑ c ∈ insert 0 T, (fun a z => coef a * F (f z)) c (b + d * c) = 0 := by
    intro b d
    have h1 := relation hh hu F hF n hn b d
    rw [Finset.sum_insert h0T, hT, Finset.sum_map]
    simp only [Function.Embedding.coeFn_mk, hcu, mul_zero, add_zero]
    have e0 : coef 0 = -∑ c ∈ n.support, n c := by simp [hcoef]
    rw [e0]
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h1
    linear_combination h1
  have hcard : (insert 0 T).card = n.support.card + 1 := by
    rw [Finset.card_insert_of_notMem h0T, hT, Finset.card_map]
  obtain ⟨c, hc⟩ := Finsupp.support_nonempty_iff.2 hn0
  intro k x
  have h1 := elim n.support.card (insert 0 T) (fun a z => coef a * F (f z)) hcard hrel (c : ℂ) (by
    rw [Finset.mem_insert]; right
    rw [hT, Finset.mem_map]; exact ⟨c, hc, rfl⟩) k x
  have h2 := D_iter_smul k (coef (c : ℂ)) n.support.card (fun z => F (f z)) x
  rw [h2, hcu] at h1
  exact (mul_eq_zero.1 h1).resolve_left (Finsupp.mem_support_iff.1 hc)

theorem irreducible (hh : ∀ (t : ℂˣ) (v : N), v ∈ W → h t v ∈ W) (hu : ∀ (b : ℂ) (v : N), v ∈ W → u b v ∈ W)
    (hs : ∀ v : N, v ∈ W → s v ∈ W) : W = ⊥ ∨ W = ⊤ := by
  by_contra! hcon
  obtain ⟨hb, ht⟩ := hcon
  obtain ⟨n, hn, hn0⟩ := (Submodule.ne_bot_iff W).1 hb
  obtain ⟨F, hF0, hFW⟩ := Submodule.exists_le_ker_of_lt_top W (lt_top_iff_ne_top.2 ht)
  have hF : ∀ v ∈ W, F v = 0 := fun v hv => hFW hv
  have hG : ∀ v ∈ W, (F.comp s) v = 0 := fun v hv => hF _ (hs v hv)
  have g1 := gp hh hu F hF n hn hn0
  have g2 := gp hh hu (F.comp s) hG n hn hn0
  set φ : ℂ → ℂ := fun z => F (f z) with hφ
  set ψ : ℂ → ℂ := fun z => (F.comp s) (f z) with hψ
  have hφ0 : φ 0 = 0 := by simp [hφ, f_zero]
  have hψ0 : ψ 0 = 0 := by simp [hψ, f_zero]
  have rel : ∀ z : ℂ, z ≠ 0 → ψ z = -z * φ (-z⁻¹) := by
    intro z _
    simp only [hψ, hφ, LinearMap.comp_apply]
    rw [s_f, map_smul, smul_eq_mul]
  have rel' : ∀ z : ℂ, z ≠ 0 → (fun w => -φ w) z = -z * ψ (-z⁻¹) := by
    intro z hz
    have hz' : -z⁻¹ ≠ 0 := neg_ne_zero.2 (inv_ne_zero hz)
    rw [rel _ hz']
    have : -(-z⁻¹)⁻¹ = z := by rw [inv_neg, inv_inv, neg_neg]
    rw [this]
    field_simp
  have g1' : GP n.support.card (fun w => -φ w) := by
    intro k x
    have := D_iter_smul k (-1) n.support.card φ x
    have e : (fun z => (-1 : ℂ) * φ z) = fun w => -φ w := by funext w; ring
    rw [e] at this
    rw [this, g1 k x, mul_zero]
  have h1 := homog _ φ ψ g1 g2 hφ0 rel
  have h2 := homog _ ψ _ g2 g1' hψ0 rel'
  have a1 := additive _ φ g1 h1
  have a2 := additive _ ψ g2 h2
  have hψz := hua φ ψ a1 a2 rel
  have hφz : ∀ z : ℂ, z ≠ 0 → φ z = 0 := by
    intro z hz
    have := rel' z hz
    rw [hψz, mul_zero] at this
    exact neg_eq_zero.1 this
  apply hF0
  refine Finsupp.lhom_ext fun c a => ?_
  have : (Finsupp.single c a : N) = a • f (c : ℂ) := by
    rw [f_unit, Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul]
  have h3 : F (f (c : ℂ)) = 0 := hφz c c.ne_zero
  rw [h3]
  simp

end Irr

theorem OMA.solution : type_of% @OMA.S_mo_507311.main := by
  intro W hh hu hs
  exact Irr.irreducible hh hu hs
