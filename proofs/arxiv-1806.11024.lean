import OMAStatements.S_arxiv_1806_11024

namespace OMA.S_arxiv_1806_11024.Proof

private lemma delta_add {R : Type*} [Ring R] (σ : R →+* R) (x y : R) :
    (σ (x + y) - (x + y)) = (σ x - x) + (σ y - y) := by
  rw [map_add]
  abel

private lemma delta_zero {R : Type*} [Ring R] (σ : R →+* R) :
    σ 0 - 0 = 0 := by
  simp

private lemma delta_mul {R : Type*} [CommRing R] (σ : R →+* R) (x y : R) :
    σ (x * y) - x * y = (σ x - x) * y + x * (σ y - y) + (σ x - x) * (σ y - y) := by
  rw [map_mul]
  ring

private lemma delta_iterate_add {R : Type*} [Ring R] (σ : R →+* R) :
    ∀ (n : ℕ) (x y : R),
      (fun h => σ h - h)^[n] (x + y) =
        (fun h => σ h - h)^[n] x + (fun h => σ h - h)^[n] y
  | 0, x, y => rfl
  | n + 1, x, y => by
    simp only [Function.iterate_succ_apply]
    rw [delta_add, delta_iterate_add σ n]

private lemma delta_iterate_zero {R : Type*} [Ring R] (σ : R →+* R) :
    ∀ (n : ℕ), (fun h => σ h - h)^[n] (0 : R) = 0
  | 0 => rfl
  | n + 1 => by
    simp only [Function.iterate_succ_apply, delta_zero]
    exact delta_iterate_zero σ n

private lemma delta_iterate_add_apply {R : Type*} [Ring R] (σ : R →+* R) (a b : ℕ) (x : R) :
    (fun h => σ h - h)^[a + b] x =
      (fun h => σ h - h)^[a] ((fun h => σ h - h)^[b] x) :=
  Function.iterate_add_apply (fun h => σ h - h) a b x

private lemma delta_iterate_succ {R : Type*} [Ring R] (σ : R →+* R) (n : ℕ) (x : R) :
    (fun h => σ h - h)^[n] (σ x - x) = (fun h => σ h - h)^[n + 1] x :=
  (Function.iterate_succ_apply (fun h => σ h - h) n x).symm

private lemma delta_iterate_succ' {R : Type*} [Ring R] (σ : R →+* R) (n : ℕ) (x : R) :
    σ ((fun h => σ h - h)^[n] x) - (fun h => σ h - h)^[n] x =
      (fun h => σ h - h)^[n + 1] x :=
  (Function.iterate_succ_apply' (fun h => σ h - h) n x).symm

private lemma delta_iterate_mul_zero_of_sum {R : Type*} [CommRing R] (σ : R →+* R) :
    ∀ (s a b : ℕ), a + b = s → 1 ≤ a → 1 ≤ b →
      ∀ (u v : R),
        (fun h => σ h - h)^[a] u = 0 →
        (fun h => σ h - h)^[b] v = 0 →
        (fun h => σ h - h)^[a + b - 1] (u * v) = 0 := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hab ha hb u v hu hv
    rcases eq_or_lt_of_le ha with rfl | ha1
    · rcases eq_or_lt_of_le hb with rfl | hb1
      · simp only [Nat.reduceAdd, Nat.add_one_sub_one, Function.iterate_one] at hu hv ⊢
        rw [delta_mul, hu, hv]
        ring
      · have hb' : 1 ≤ b - 1 := Nat.le_sub_of_add_le hb1
        have hstep : 1 + b - 1 = (1 + (b - 1) - 1) + 1 := by omega
        rw [hstep, Function.iterate_succ_apply, delta_mul]
        simp only [Function.iterate_one] at hu
        rw [hu, zero_mul, zero_add, zero_mul, add_zero]
        apply ih (1 + (b - 1)) (by omega) 1 (b - 1) rfl le_rfl hb' u (σ v - v) hu
        rw [delta_iterate_succ, Nat.sub_add_cancel hb]
        exact hv
    · have ha' : 1 ≤ a - 1 := Nat.le_sub_of_add_le ha1
      rcases eq_or_lt_of_le hb with rfl | hb1
      · have hstep : a + 1 - 1 = ((a - 1) + 1 - 1) + 1 := by omega
        rw [hstep, Function.iterate_succ_apply, delta_mul]
        simp only [Function.iterate_one] at hv
        rw [hv, mul_zero, add_zero, mul_zero, add_zero]
        apply ih ((a - 1) + 1) (by omega) (a - 1) 1 rfl ha' le_rfl (σ u - u) v
        · rw [delta_iterate_succ, Nat.sub_add_cancel ha]
          exact hu
        · exact hv
      · have hb' : 1 ≤ b - 1 := Nat.le_sub_of_add_le hb1
        have hstep : a + b - 1 = (a + b - 2) + 1 := by omega
        rw [hstep, Function.iterate_succ_apply, delta_mul, delta_iterate_add, delta_iterate_add]
        have h1 : (fun h => σ h - h)^[a + b - 2] ((σ u - u) * v) = 0 := by
          have heq : a + b - 2 = (a - 1) + b - 1 := by omega
          rw [heq]
          apply ih ((a - 1) + b) (by omega) (a - 1) b rfl ha' hb (σ u - u) v
          · rw [delta_iterate_succ, Nat.sub_add_cancel ha]
            exact hu
          · exact hv
        have h2 : (fun h => σ h - h)^[a + b - 2] (u * (σ v - v)) = 0 := by
          have heq : a + b - 2 = a + (b - 1) - 1 := by omega
          rw [heq]
          apply ih (a + (b - 1)) (by omega) a (b - 1) rfl ha hb' u (σ v - v) hu
          rw [delta_iterate_succ, Nat.sub_add_cancel hb]
          exact hv
        have h3 : (fun h => σ h - h)^[a + b - 2] ((σ u - u) * (σ v - v)) = 0 := by
          have heq : a + b - 2 = ((a - 1) + (b - 1) - 1) + 1 := by omega
          rw [heq, Function.iterate_succ_apply']
          have hz : (fun h => σ h - h)^[(a - 1) + (b - 1) - 1] ((σ u - u) * (σ v - v)) = 0 := by
            apply ih ((a - 1) + (b - 1)) (by omega) (a - 1) (b - 1) rfl ha' hb' (σ u - u) (σ v - v)
            · rw [delta_iterate_succ, Nat.sub_add_cancel ha]
              exact hu
            · rw [delta_iterate_succ, Nat.sub_add_cancel hb]
              exact hv
          rw [hz]
          exact delta_zero σ
        rw [h1, h2, h3, zero_add, zero_add]

private lemma delta_iterate_mul_top {R : Type*} [CommRing R] (σ : R →+* R) :
    ∀ (s a b : ℕ), a + b = s → 1 ≤ a → 1 ≤ b →
      ∀ (u v : R),
        (fun h => σ h - h)^[a] u = 0 →
        (fun h => σ h - h)^[b] v = 0 →
        (fun h => σ h - h)^[a + b - 2] (u * v) =
          (Nat.choose (a + b - 2) (a - 1) : R) *
            ((fun h => σ h - h)^[a - 1] u) *
            ((fun h => σ h - h)^[b - 1] v) := by
  intro s
  induction s using Nat.strong_induction_on with
  | h s ih =>
    intro a b hab ha hb u v hu hv
    rcases eq_or_lt_of_le ha with rfl | ha1
    · rcases eq_or_lt_of_le hb with rfl | hb1
      · simp
      · have hb' : 1 ≤ b - 1 := Nat.le_sub_of_add_le hb1
        have hstep : 1 + b - 2 = (1 + (b - 1) - 2) + 1 := by omega
        rw [hstep, Function.iterate_succ_apply, delta_mul]
        simp only [Function.iterate_one] at hu
        rw [hu, zero_mul, zero_add, zero_mul, add_zero]
        have hrec := ih (1 + (b - 1)) (by omega) 1 (b - 1) rfl le_rfl hb' u (σ v - v) hu (by
          rw [delta_iterate_succ, Nat.sub_add_cancel hb]
          exact hv)
        rw [hrec]
        simp only [Nat.sub_self, Nat.choose_zero_right, Nat.cast_one, one_mul,
          Function.iterate_zero_apply]
        rw [delta_iterate_succ]
        have hbe : b - 1 - 1 + 1 = b - 1 := by omega
        rw [hbe]
    · have ha' : 1 ≤ a - 1 := Nat.le_sub_of_add_le ha1
      rcases eq_or_lt_of_le hb with rfl | hb1
      · have hstep : a + 1 - 2 = ((a - 1) + 1 - 2) + 1 := by omega
        rw [hstep, Function.iterate_succ_apply, delta_mul]
        simp only [Function.iterate_one] at hv
        rw [hv, mul_zero, add_zero, mul_zero, add_zero]
        have hrec := ih ((a - 1) + 1) (by omega) (a - 1) 1 rfl ha' le_rfl (σ u - u) v (by
          rw [delta_iterate_succ, Nat.sub_add_cancel ha]
          exact hu) hv
        rw [hrec]
        have hc1 : Nat.choose ((a - 1) + 1 - 2) (a - 1 - 1) = 1 := by
          have : (a - 1) + 1 - 2 = a - 1 - 1 := by omega
          rw [this, Nat.choose_self]
        have hc2 : Nat.choose ((a - 1) + 1 - 2 + 1) (a - 1) = 1 := by
          have : (a - 1) + 1 - 2 + 1 = a - 1 := by omega
          rw [this, Nat.choose_self]
        rw [hc1, hc2, Nat.cast_one, one_mul, one_mul]
        simp only [Nat.sub_self, Function.iterate_zero_apply]
        rw [delta_iterate_succ]
        have hae : a - 1 - 1 + 1 = a - 1 := by omega
        rw [hae]
      · have hb' : 1 ≤ b - 1 := Nat.le_sub_of_add_le hb1
        have hstep : a + b - 2 = (a + b - 3) + 1 := by omega
        rw [hstep, Function.iterate_succ_apply, delta_mul, delta_iterate_add, delta_iterate_add]
        have h1 : (fun h => σ h - h)^[a + b - 3] ((σ u - u) * v) =
            (Nat.choose (a + b - 3) (a - 2) : R) *
              ((fun h => σ h - h)^[a - 1] u) * ((fun h => σ h - h)^[b - 1] v) := by
          have heq1 : a + b - 3 = (a - 1) + b - 2 := by omega
          have heq2 : a - 2 = a - 1 - 1 := by omega
          rw [heq1, heq2]
          have hrec := ih ((a - 1) + b) (by omega) (a - 1) b rfl ha' hb (σ u - u) v (by
            rw [delta_iterate_succ, Nat.sub_add_cancel ha]
            exact hu) hv
          rw [hrec, delta_iterate_succ]
          have hae : a - 1 - 1 + 1 = a - 1 := by omega
          rw [hae]
        have h2 : (fun h => σ h - h)^[a + b - 3] (u * (σ v - v)) =
            (Nat.choose (a + b - 3) (a - 1) : R) *
              ((fun h => σ h - h)^[a - 1] u) * ((fun h => σ h - h)^[b - 1] v) := by
          have heq1 : a + b - 3 = a + (b - 1) - 2 := by omega
          rw [heq1]
          have hrec := ih (a + (b - 1)) (by omega) a (b - 1) rfl ha hb' u (σ v - v) hu (by
            rw [delta_iterate_succ, Nat.sub_add_cancel hb]
            exact hv)
          rw [hrec, delta_iterate_succ]
          have hbe : b - 1 - 1 + 1 = b - 1 := by omega
          rw [hbe]
        have h3 : (fun h => σ h - h)^[a + b - 3] ((σ u - u) * (σ v - v)) = 0 := by
          have heq1 : a + b - 3 = (a - 1) + (b - 1) - 1 := by omega
          rw [heq1]
          apply delta_iterate_mul_zero_of_sum σ ((a - 1) + (b - 1)) (a - 1) (b - 1) rfl ha' hb'
          · rw [delta_iterate_succ, Nat.sub_add_cancel ha]
            exact hu
          · rw [delta_iterate_succ, Nat.sub_add_cancel hb]
            exact hv
        rw [h1, h2, h3, add_zero]
        have hpascal : Nat.choose (a + b - 3 + 1) (a - 1) =
            Nat.choose (a + b - 3) (a - 2) + Nat.choose (a + b - 3) (a - 1) := by
          have h2' : a - 1 = (a - 2) + 1 := by omega
          rw [h2', Nat.choose_succ_succ]
        rw [hpascal, Nat.cast_add]
        ring

end OMA.S_arxiv_1806_11024.Proof

theorem OMA.solution : type_of% @OMA.S_arxiv_1806_11024.main := by
  intro p hp k _ _ m σ f g d e hf hg hd he hle
  set Δ : MvPolynomial (Fin m) k → MvPolynomial (Fin m) k := fun h => σ h - h
  have hd_mem := hd.1
  have he_mem := he.1
  have hd_pos : 0 < d := hd_mem.1
  have he_pos : 0 < e := he_mem.1
  have hd_zero : Δ^[d] f = 0 := hd_mem.2
  have he_zero : Δ^[e] g = 0 := he_mem.2
  refine ⟨⟨by omega, ?_⟩, ?_⟩
  · exact OMA.S_arxiv_1806_11024.Proof.delta_iterate_mul_zero_of_sum
      σ.toRingHom (d + e) d e rfl hd_pos he_pos f g hd_zero he_zero
  · intro i hi
    by_contra hlt
    have hile : i ≤ d + e - 2 := by omega
    have hi_pos : 0 < i := hi.1
    have hi_zero : Δ^[i] (f * g) = 0 := hi.2
    have htop_zero : Δ^[d + e - 2] (f * g) = 0 := by
      have hsplit : d + e - 2 = (d + e - 2 - i) + i := by omega
      rw [hsplit, Function.iterate_add_apply, hi_zero]
      exact OMA.S_arxiv_1806_11024.Proof.delta_iterate_zero σ.toRingHom _
    have htop_eq := OMA.S_arxiv_1806_11024.Proof.delta_iterate_mul_top
      σ.toRingHom (d + e) d e rfl hd_pos he_pos f g hd_zero he_zero
    dsimp only [Δ] at htop_zero
    change (fun h => σ.toRingHom h - h)^[d + e - 2] (f * g) = 0 at htop_zero
    rw [htop_zero] at htop_eq
    have hdf : Δ^[d - 1] f ≠ 0 := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt hd_pos) with hd1 | hd1
      · rw [← hd1, Nat.sub_self, Function.iterate_zero_apply]
        exact hf
      · intro h0
        have hmem : d - 1 ∈ {i | 0 < i ∧ Δ^[i] f = 0} := ⟨by omega, h0⟩
        have := hd.2 hmem
        omega
    have heg : Δ^[e - 1] g ≠ 0 := by
      rcases eq_or_lt_of_le (Nat.succ_le_of_lt he_pos) with he1 | he1
      · rw [← he1, Nat.sub_self, Function.iterate_zero_apply]
        exact hg
      · intro h0
        have hmem : e - 1 ∈ {i | 0 < i ∧ Δ^[i] g = 0} := ⟨by omega, h0⟩
        have := he.2 hmem
        omega
    have hc_ndvd : ¬ p ∣ Nat.choose (d + e - 2) (d - 1) := by
      intro hdvd
      have hfac_eq := Nat.choose_mul_factorial_mul_factorial (show d - 1 ≤ d + e - 2 by omega)
      have hp_fac : p ∣ Nat.factorial (d + e - 2) := by
        rw [← hfac_eq]
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      have hp_le : p ≤ d + e - 2 := (hp.out.dvd_factorial).1 hp_fac
      omega
    have hc_ne : (Nat.choose (d + e - 2) (d - 1) : MvPolynomial (Fin m) k) ≠ 0 := by
      intro h0
      have h0k : (Nat.choose (d + e - 2) (d - 1) : k) = 0 := by
        apply MvPolynomial.C_injective (R := k) (σ := Fin m)
        simpa using h0
      exact hc_ndvd ((CharP.cast_eq_zero_iff k p _).1 h0k)
    have hprod_ne : (Nat.choose (d + e - 2) (d - 1) : MvPolynomial (Fin m) k) *
        (Δ^[d - 1] f) * (Δ^[e - 1] g) ≠ 0 :=
      mul_ne_zero (mul_ne_zero hc_ne hdf) heg
    exact hprod_ne htop_eq.symm
