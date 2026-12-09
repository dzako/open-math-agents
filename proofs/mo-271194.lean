import OMAStatements.S_mo_271194

/-!
# Proof for MathOverflow 271194

For every linear recurrence `a(n) = ∑ i, c i * r i ^ n` whose zero set is a finite union of
arithmetic progressions `p.1 + p.2 * k` (`p ∈ s`), the projective points `[r_0^(n/d) : ... : r_t^(n/d)]`
for zeros `a(n) = 0` with `d ∣ n` and no vanishing nonempty proper subsum form a finite set:
- If `p.2 = 0`, then `n = p.1` is fixed, leaving at most one projective point when `p.1 = 0`
  (since `0 / d = 0`) and finitely many divisors `d ∣ p.1` when `p.1 > 0`.
- If `p.2 > 0`, grouping terms by `r_i ^ p.2` and eliminating distinct exponential bases
  shows every `r_i ^ p.2`-equivalence class sums to zero along the progression. Non-vanishing
  of nonempty proper subsums at any valid `(n, d)` forces all `r_i ^ p.2` to coincide with
  `r_j ^ p.2`, so `[r_i ^ m] = [r_i ^ (m % p.2)]` takes at most `p.2` values.
-/

open scoped BigOperators LinearAlgebra.Projectivization

namespace OMA.P_mo_271194

/-- If `g` is injective on `s` and `∑ i ∈ s, f i * g i ^ k = 0` for all `k : ℕ`, then `f`
vanishes identically on `s`. -/
private lemma vanish_of_sum_mul_pow_eq_zero {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f g : ι → ℂ) (hg : Set.InjOn g s)
    (hsum : ∀ k : ℕ, ∑ i ∈ s, f i * g i ^ k = 0) :
    ∀ i ∈ s, f i = 0 := by
  induction s using Finset.induction generalizing f with
  | empty =>
    intro i hi
    simp at hi
  | insert a s ha ih =>
    have hg_s : Set.InjOn g s := hg.mono (Finset.subset_insert a s)
    have hsum' : ∀ k : ℕ, ∑ i ∈ s, (f i * (g i - g a)) * g i ^ k = 0 := by
      intro k
      have h1 := hsum (k + 1)
      have h0 := hsum k
      have hdiff : ∑ i ∈ insert a s, (f i * (g i - g a)) * g i ^ k = 0 := by
        calc
          ∑ i ∈ insert a s, (f i * (g i - g a)) * g i ^ k
              = ∑ i ∈ insert a s, (f i * g i ^ (k + 1) - g a * (f i * g i ^ k)) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [pow_succ']
                ring
          _ = (∑ i ∈ insert a s, f i * g i ^ (k + 1)) -
                g a * (∑ i ∈ insert a s, f i * g i ^ k) := by
                rw [Finset.sum_sub_distrib, Finset.mul_sum]
          _ = 0 := by rw [h1, h0, mul_zero, sub_zero]
      rw [Finset.sum_insert ha] at hdiff
      simpa using hdiff
    have hs_zero : ∀ i ∈ s, f i * (g i - g a) = 0 := ih _ hg_s hsum'
    have hf_s : ∀ i ∈ s, f i = 0 := by
      intro i hi
      have hne : g i ≠ g a := by
        intro heq
        have hia : i = a := hg (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a s) heq
        exact ha (hia ▸ hi)
      exact (mul_eq_zero.mp (hs_zero i hi)).resolve_right (sub_ne_zero.mpr hne)
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · have h0 := hsum 0
      rw [Finset.sum_insert ha] at h0
      have hrest : ∑ x ∈ s, f x * g x ^ 0 = 0 :=
        Finset.sum_eq_zero fun x hx => by simp [hf_s x hx]
      rw [hrest, add_zero] at h0
      simpa using h0
    · exact hf_s i his

/-- For a single arithmetic progression `(a, b)` covering zeros of `recurrence c r`, the valid
projective points form a finite set. -/
private lemma finite_slice {t : ℕ} (c r : Fin (t + 1) → ℂ)
    (j : Fin (t + 1)) (hj : r j ≠ 0) (a b : ℕ)
    (hprog : ∀ k : ℕ, OMA.S_mo_271194.recurrence c r (a + b * k) = 0) :
    Set.Finite {P : ℙ ℂ (Fin (t + 1) → ℂ) |
      ∃ k d : ℕ, 0 < d ∧ d ∣ (a + b * k) ∧
        (∀ A : Finset (Fin (t + 1)), A.Nonempty → A ≠ Finset.univ →
          ∑ i ∈ A, c i * (r i ^ ((a + b * k) / d)) ^ d ≠ 0) ∧
        P = Projectivization.mk ℂ (fun i => r i ^ ((a + b * k) / d))
          (fun h => (pow_ne_zero _ hj) (congrFun h j))} := by
  rcases Nat.eq_zero_or_pos b with rfl | hb_pos
  · by_cases ha0 : a = 0
    · subst ha0
      refine (Set.finite_singleton (Projectivization.mk ℂ (fun _ : Fin (t + 1) => (1 : ℂ))
        (fun h => one_ne_zero (congrFun h j)))).subset ?_
      intro P hP
      rcases hP with ⟨k, d, -, -, -, rfl⟩
      simp only [zero_mul, add_zero, Nat.zero_div, pow_zero]
      exact Set.mem_singleton _
    · have ha_pos : 0 < a := Nat.pos_of_ne_zero ha0
      refine ((Finset.Icc 1 a).finite_toSet.image fun d : ℕ =>
        Projectivization.mk ℂ (fun i => r i ^ (a / d))
          (fun h => (pow_ne_zero _ hj) (congrFun h j))).subset ?_
      intro P hP
      rcases hP with ⟨k, d, hd_pos, hd_dvd, -, rfl⟩
      simp only [zero_mul, add_zero] at hd_dvd ⊢
      exact ⟨d, Finset.mem_Icc.mpr ⟨hd_pos, Nat.le_of_dvd ha_pos hd_dvd⟩, rfl⟩
  · by_cases hne : ({P : ℙ ℂ (Fin (t + 1) → ℂ) |
        ∃ k d : ℕ, 0 < d ∧ d ∣ (a + b * k) ∧
          (∀ A : Finset (Fin (t + 1)), A.Nonempty → A ≠ Finset.univ →
            ∑ i ∈ A, c i * (r i ^ ((a + b * k) / d)) ^ d ≠ 0) ∧
          P = Projectivization.mk ℂ (fun i => r i ^ ((a + b * k) / d))
            (fun h => (pow_ne_zero _ hj) (congrFun h j))}).Nonempty
    · rcases hne with ⟨_, k₀, d₀, -, hd₀_dvd, hA₀, -⟩
      let Z : Finset ℂ := Finset.univ.image fun i : Fin (t + 1) => r i ^ b
      let E (z : ℂ) : Finset (Fin (t + 1)) := Finset.univ.filter fun i => r i ^ b = z
      have hsumZ : ∀ k : ℕ, ∑ z ∈ Z, (∑ i ∈ E z, c i * r i ^ a) * z ^ k = 0 := by
        intro k
        have hstep : ∑ z ∈ Z, (∑ i ∈ E z, c i * r i ^ a) * z ^ k =
            ∑ z ∈ Z, ∑ i ∈ E z, c i * r i ^ (a + b * k) := by
          refine Finset.sum_congr rfl fun z _ => ?_
          rw [Finset.sum_mul]
          refine Finset.sum_congr rfl fun i hi => ?_
          have hri : r i ^ b = z := (Finset.mem_filter.mp hi).2
          calc
            c i * r i ^ a * z ^ k = c i * (r i ^ a * (r i ^ b) ^ k) := by rw [hri, mul_assoc]
            _ = c i * r i ^ (a + b * k) := by rw [← pow_mul, ← pow_add]
        rw [hstep]
        have hfib : ∑ z ∈ Z, ∑ i ∈ E z, c i * r i ^ (a + b * k) =
            ∑ i ∈ Finset.univ, c i * r i ^ (a + b * k) := by
          refine Finset.sum_fiberwise_of_maps_to (fun i _ => ?_) (fun i => c i * r i ^ (a + b * k))
          exact Finset.mem_image_of_mem _ (Finset.mem_univ i)
        rw [hfib]
        exact hprog k
      have hcoeffZ := vanish_of_sum_mul_pow_eq_zero Z
        (fun z => ∑ i ∈ E z, c i * r i ^ a) id (Set.injOn_id _) hsumZ
      let z₀ : ℂ := r j ^ b
      have hz₀ : z₀ ∈ Z := Finset.mem_image_of_mem _ (Finset.mem_univ j)
      have hEz₀_a : ∑ i ∈ E z₀, c i * r i ^ a = 0 := hcoeffZ z₀ hz₀
      have hEz₀_n : ∑ i ∈ E z₀, c i * (r i ^ ((a + b * k₀) / d₀)) ^ d₀ = 0 := by
        calc
          ∑ i ∈ E z₀, c i * (r i ^ ((a + b * k₀) / d₀)) ^ d₀
              = ∑ i ∈ E z₀, c i * r i ^ (a + b * k₀) := by
                refine Finset.sum_congr rfl fun i _ => ?_
                rw [← pow_mul, Nat.div_mul_cancel hd₀_dvd]
          _ = ∑ i ∈ E z₀, (c i * r i ^ a) * z₀ ^ k₀ := by
                refine Finset.sum_congr rfl fun i hi => ?_
                have hri : r i ^ b = z₀ := (Finset.mem_filter.mp hi).2
                rw [pow_add, pow_mul, hri, mul_assoc]
          _ = (∑ i ∈ E z₀, c i * r i ^ a) * z₀ ^ k₀ := by rw [← Finset.sum_mul]
          _ = 0 := by rw [hEz₀_a, zero_mul]
      have hEz₀_ne : (E z₀).Nonempty := ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, rfl⟩⟩
      have hEz₀_univ : E z₀ = Finset.univ := by
        by_contra hne_univ
        exact hA₀ (E z₀) hEz₀_ne hne_univ hEz₀_n
      have hall_pow : ∀ i : Fin (t + 1), r i ^ b = r j ^ b := by
        intro i
        have hi : i ∈ E z₀ := hEz₀_univ ▸ Finset.mem_univ i
        exact (Finset.mem_filter.mp hi).2
      refine ((Finset.range b).finite_toSet.image fun rem : ℕ =>
        Projectivization.mk ℂ (fun i => r i ^ rem)
          (fun h => (pow_ne_zero _ hj) (congrFun h j))).subset ?_
      intro P hP
      rcases hP with ⟨k, d, -, -, -, rfl⟩
      let m : ℕ := (a + b * k) / d
      refine ⟨m % b, Finset.mem_range.mpr (Nat.mod_lt m hb_pos), ?_⟩
      symm
      rw [Projectivization.mk_eq_mk_iff]
      refine ⟨Units.mk0 ((r j ^ b) ^ (m / b)) (pow_ne_zero _ (pow_ne_zero _ hj)), ?_⟩
      ext i
      change (r j ^ b) ^ (m / b) * r i ^ (m % b) = r i ^ m
      rw [← hall_pow i, ← pow_mul, ← pow_add, Nat.div_add_mod m b]
    · rw [Set.not_nonempty_iff_eq_empty.mp hne]
      exact Set.finite_empty

end OMA.P_mo_271194

theorem OMA.solution : type_of% @OMA.S_mo_271194.main := by
  intro t c r _ _ j hj s hs
  have hsub : {P : ℙ ℂ (Fin (t + 1) → ℂ) |
      ∃ n d : ℕ, 0 < d ∧ d ∣ n ∧ OMA.S_mo_271194.recurrence c r n = 0 ∧
        (∀ A : Finset (Fin (t + 1)), A.Nonempty → A ≠ Finset.univ →
          ∑ i ∈ A, c i * (r i ^ (n / d)) ^ d ≠ 0) ∧
        P = Projectivization.mk ℂ (fun i => r i ^ (n / d))
          (fun h => (pow_ne_zero _ hj) (congrFun h j))} ⊆
      ⋃ p ∈ (s : Set (ℕ × ℕ)), {P : ℙ ℂ (Fin (t + 1) → ℂ) |
        ∃ k d : ℕ, 0 < d ∧ d ∣ (p.1 + p.2 * k) ∧
          (∀ A : Finset (Fin (t + 1)), A.Nonempty → A ≠ Finset.univ →
            ∑ i ∈ A, c i * (r i ^ ((p.1 + p.2 * k) / d)) ^ d ≠ 0) ∧
          P = Projectivization.mk ℂ (fun i => r i ^ ((p.1 + p.2 * k) / d))
            (fun h => (pow_ne_zero _ hj) (congrFun h j))} := by
    intro P hP
    rcases hP with ⟨n, d, hd_pos, hd_dvd, hrec, hA, rfl⟩
    have hn : n ∈ ⋃ p ∈ (s : Set (ℕ × ℕ)), Set.range (fun k : ℕ => p.1 + p.2 * k) := by
      rw [← hs]
      exact hrec
    simp only [Set.mem_iUnion, Set.mem_range, exists_prop] at hn
    rcases hn with ⟨p, hp_s, k, hpk⟩
    refine Set.mem_biUnion hp_s ?_
    refine ⟨k, d, hd_pos, hpk.symm ▸ hd_dvd, ?_, ?_⟩
    · simpa [hpk] using hA
    · simp [hpk]
  refine (s.finite_toSet.biUnion fun p hp => ?_).subset hsub
  refine OMA.P_mo_271194.finite_slice c r j hj p.1 p.2 fun k => ?_
  have hk : p.1 + p.2 * k ∈ {n | OMA.S_mo_271194.recurrence c r n = 0} := by
    rw [hs]
    exact Set.mem_biUnion hp ⟨k, rfl⟩
  exact hk
