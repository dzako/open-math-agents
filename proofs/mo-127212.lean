import OMAStatements.S_mo_127212

namespace OMA.S_mo_127212

open MvPolynomial

private lemma toFiber_surjective {p : ℕ} (hp : p.Prime) :
    Function.Surjective (toFiber p) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  apply MvPolynomial.map_surjective (Int.castRingHom (ZMod p))
  intro z
  exact ⟨(z.val : ℤ), by simp⟩

private lemma ker_toFiber_le {p : ℕ} {P : Ideal ZXY} (hP : (C (p : ℤ) : ZXY) ∈ P) :
    RingHom.ker (toFiber p) ≤ P := by
  intro f hf
  rw [RingHom.mem_ker] at hf
  have hdvd : ∀ m : Fin 2 →₀ ℕ, (p : ℤ) ∣ f.coeff m := by
    intro m
    have hcoeff : ((f.coeff m : ℤ) : ZMod p) = 0 := by
      have h0 := congrArg (fun g => MvPolynomial.coeff m g) hf
      simpa [toFiber, MvPolynomial.coeff_map] using h0
    exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hcoeff
  let g : ZXY := ∑ m ∈ f.support, monomial m (f.coeff m / (p : ℤ))
  have hfg : C (p : ℤ) * g = f := by
    simp only [g, Finset.mul_sum, C_mul_monomial]
    conv_rhs => rw [f.as_sum]
    apply Finset.sum_congr rfl
    intro m _
    rw [Int.mul_ediv_cancel' (hdvd m)]
  rw [← hfg]
  exact P.mul_mem_right g hP

private lemma prime_of_comap_ne_bot {P : Ideal ZXY} (hP : P.IsPrime)
    (hne : P.comap (algebraMap ℤ ZXY) ≠ ⊥) :
    ∃ p : ℕ, p.Prime ∧ (C (p : ℤ) : ZXY) ∈ P := by
  set Q := P.comap (algebraMap ℤ ZXY)
  have hQ : Q.IsPrime := hP.comap _
  let d : ℤ := Submodule.IsPrincipal.generator Q
  have hQ_span : Q = Ideal.span {d} := (Submodule.IsPrincipal.span_singleton_generator Q).symm
  have hd0 : d ≠ 0 := by
    intro hd
    apply hne
    rw [hQ_span, hd, Ideal.span_singleton_eq_bot]
  let p : ℕ := d.natAbs
  have hp0 : p ≠ 0 := Int.natAbs_ne_zero.mpr hd0
  have hdp : d ∣ (p : ℤ) := Int.dvd_natAbs_self
  have hpd : (p : ℤ) ∣ d := Int.natAbs_dvd.mpr dvd_rfl
  have hpQ : (p : ℤ) ∈ Q := by
    rw [hQ_span, Ideal.mem_span_singleton]
    exact hdp
  have hp_prime_int : Prime (p : ℤ) := by
    refine ⟨Int.ofNat_ne_zero.mpr hp0, ?_, ?_⟩
    · intro hunit
      have hd_unit : IsUnit d := isUnit_of_dvd_unit hdp hunit
      have h1Q : (1 : ℤ) ∈ Q := by
        rw [hQ_span, Ideal.mem_span_singleton]
        exact hd_unit.dvd
      exact hQ.ne_top ((Ideal.eq_top_iff_one Q).mpr h1Q)
    · intro a b hab
      have habQ : a * b ∈ Q := by
        rw [hQ_span, Ideal.mem_span_singleton]
        exact dvd_trans hdp hab
      rcases hQ.mem_or_mem habQ with haQ | hbQ
      · left
        rw [hQ_span, Ideal.mem_span_singleton] at haQ
        exact dvd_trans hpd haQ
      · right
        rw [hQ_span, Ideal.mem_span_singleton] at hbQ
        exact dvd_trans hpd hbQ
  have hp_prime : p.Prime := Nat.prime_iff_prime_int.mpr hp_prime_int
  refine ⟨p, hp_prime, ?_⟩
  simpa [Q, MvPolynomial.algebraMap_eq] using hpQ

private lemma clearDenom (y : MvPolynomial (Fin 2) ℚ) :
    ∃ (d : ℕ) (q : ZXY), d ≠ 0 ∧ C (d : ℚ) * y = toGeneric q := by
  induction y using MvPolynomial.induction_on with
  | C a =>
    refine ⟨a.den, C a.num, a.den_nz, ?_⟩
    rw [← map_mul, mul_comm, Rat.mul_den_eq_num]
    simp [toGeneric]
  | add f g ihf ihg =>
    rcases ihf with ⟨d1, q1, hd1, hf⟩
    rcases ihg with ⟨d2, q2, hd2, hg⟩
    refine ⟨d1 * d2, C (d2 : ℤ) * q1 + C (d1 : ℤ) * q2, Nat.mul_ne_zero hd1 hd2, ?_⟩
    push_cast
    rw [map_mul, mul_add]
    have h1 : C (d1 : ℚ) * C (d2 : ℚ) * f = C (d2 : ℚ) * (C (d1 : ℚ) * f) := by ring
    have h2 : C (d1 : ℚ) * C (d2 : ℚ) * g = C (d1 : ℚ) * (C (d2 : ℚ) * g) := by ring
    rw [h1, h2, hf, hg]
    simp [toGeneric, map_add, map_mul]
  | mul_X f i ih =>
    rcases ih with ⟨d, q, hd, hf⟩
    refine ⟨d, q * X i, hd, ?_⟩
    rw [← mul_assoc, hf]
    simp [toGeneric, map_mul]

private lemma mem_map_toGeneric_iff {P : Ideal ZXY} {x : MvPolynomial (Fin 2) ℚ} :
    x ∈ P.map toGeneric ↔ ∃ (d : ℕ) (p : ZXY), d ≠ 0 ∧ p ∈ P ∧ C (d : ℚ) * x = toGeneric p := by
  constructor
  · intro hx
    let S : Ideal (MvPolynomial (Fin 2) ℚ) :=
      { carrier := { z | ∃ (d : ℕ) (p : ZXY), d ≠ 0 ∧ p ∈ P ∧ C (d : ℚ) * z = toGeneric p }
        zero_mem' := ⟨1, 0, one_ne_zero, P.zero_mem, by simp⟩
        add_mem' := by
          rintro a b ⟨d1, p1, hd1, hp1, ha⟩ ⟨d2, p2, hd2, hp2, hb⟩
          refine ⟨d1 * d2, C (d2 : ℤ) * p1 + C (d1 : ℤ) * p2, Nat.mul_ne_zero hd1 hd2,
            P.add_mem (P.mul_mem_left _ hp1) (P.mul_mem_left _ hp2), ?_⟩
          push_cast
          rw [map_mul, mul_add]
          have h1 : C (d1 : ℚ) * C (d2 : ℚ) * a = C (d2 : ℚ) * (C (d1 : ℚ) * a) := by ring
          have h2 : C (d1 : ℚ) * C (d2 : ℚ) * b = C (d1 : ℚ) * (C (d2 : ℚ) * b) := by ring
          rw [h1, h2, ha, hb]
          simp [toGeneric, map_add, map_mul]
        smul_mem' := by
          rintro y z ⟨d, p, hd, hp, hz⟩
          rcases clearDenom y with ⟨e, q, he, hy⟩
          refine ⟨e * d, q * p, Nat.mul_ne_zero he hd, P.mul_mem_left q hp, ?_⟩
          push_cast
          rw [map_mul, smul_eq_mul]
          have hmul : C (e : ℚ) * C (d : ℚ) * (y * z) = (C (e : ℚ) * y) * (C (d : ℚ) * z) := by ring
          rw [hmul, hy, hz, ← map_mul] }
    have hle : P.map toGeneric ≤ S := by
      rw [Ideal.map_le_iff_le_comap]
      intro p hp
      exact ⟨1, p, one_ne_zero, hp, by simp⟩
    exact hle hx
  · rintro ⟨d, p, hd, hp, hdx⟩
    have hdq : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd
    have hx : x = C ((d : ℚ)⁻¹) * toGeneric p := by
      rw [← hdx, ← mul_assoc, ← map_mul, inv_mul_cancel₀ hdq, map_one, one_mul]
    rw [hx]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ hp)

private lemma toGeneric_injective : Function.Injective toGeneric :=
  MvPolynomial.map_injective _ Int.cast_injective

private lemma generic_prime_of_comap_bot {P : Ideal ZXY} (hP : P.IsPrime)
    (hbot : P.comap (algebraMap ℤ ZXY) = ⊥) :
    ∃ J : Ideal (MvPolynomial (Fin 2) ℚ), J.IsPrime ∧ J.comap toGeneric = P := by
  have hC_not_mem : ∀ d : ℕ, d ≠ 0 → (C (d : ℤ) : ZXY) ∉ P := by
    intro d hd hmem
    have hcomap : (d : ℤ) ∈ P.comap (algebraMap ℤ ZXY) := by
      simpa [MvPolynomial.algebraMap_eq] using hmem
    rw [hbot, Ideal.mem_bot] at hcomap
    exact hd (Int.ofNat.inj hcomap)
  let J := P.map toGeneric
  have hcomap : J.comap toGeneric = P := by
    apply le_antisymm
    · intro f hf
      rw [Ideal.mem_comap, mem_map_toGeneric_iff] at hf
      rcases hf with ⟨d, p, hd, hp, hEq⟩
      have hEq' : toGeneric (C (d : ℤ) * f) = toGeneric p := by
        simpa [toGeneric, map_mul] using hEq
      have hmul : C (d : ℤ) * f = p := toGeneric_injective hEq'
      rw [← hmul] at hp
      rcases hP.mem_or_mem hp with hdP | hfP
      · exact absurd hdP (hC_not_mem d hd)
      · exact hfP
    · exact Ideal.le_comap_map
  refine ⟨J, ⟨?_, ?_⟩, hcomap⟩
  · intro htop
    have h1 : (1 : MvPolynomial (Fin 2) ℚ) ∈ J := htop ▸ Submodule.mem_top
    rw [mem_map_toGeneric_iff] at h1
    rcases h1 with ⟨d, p, hd, hp, hEq⟩
    have hEq' : toGeneric (C (d : ℤ)) = toGeneric p := by
      simpa [toGeneric] using hEq
    have hdp : C (d : ℤ) = p := toGeneric_injective hEq'
    exact hC_not_mem d hd (hdp ▸ hp)
  · intro x y hxy
    rw [mem_map_toGeneric_iff] at hxy
    rcases hxy with ⟨d, p, hd, hp, hEq⟩
    rcases clearDenom x with ⟨e1, q1, he1, hx⟩
    rcases clearDenom y with ⟨e2, q2, he2, hy⟩
    have hEq' : toGeneric (C (d : ℤ) * (q1 * q2)) = toGeneric (C ((e1 * e2 : ℕ) : ℤ) * p) := by
      have h1 : toGeneric (C (d : ℤ) * (q1 * q2)) = C (d : ℚ) * (toGeneric q1 * toGeneric q2) := by
        simp [toGeneric, map_mul]
      have h2 : toGeneric (C ((e1 * e2 : ℕ) : ℤ) * p) = C (e1 : ℚ) * C (e2 : ℚ) * toGeneric p := by
        simp [toGeneric, map_mul, Nat.cast_mul]
      rw [h1, h2, ← hx, ← hy, ← hEq]
      ring
    have hmul : C (d : ℤ) * (q1 * q2) = C ((e1 * e2 : ℕ) : ℤ) * p := toGeneric_injective hEq'
    have hq12P : q1 * q2 ∈ P := by
      have hmem : C (d : ℤ) * (q1 * q2) ∈ P := hmul ▸ P.mul_mem_left _ hp
      rcases hP.mem_or_mem hmem with hdP | hqP
      · exact absurd hdP (hC_not_mem d hd)
      · exact hqP
    rcases hP.mem_or_mem hq12P with hq1 | hq2
    · left
      rw [mem_map_toGeneric_iff]
      exact ⟨e1, q1, he1, hq1, hx⟩
    · right
      rw [mem_map_toGeneric_iff]
      exact ⟨e2, q2, he2, hq2, hy⟩

private lemma comap_isMaximal_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (J : Ideal S) (hJ : J.IsMaximal) :
    (J.comap f).IsMaximal := by
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => hJ.ne_top ((Ideal.eq_top_iff_one J).mpr (by simpa using h1)), ?_⟩
  intro K x hJK hxK hx
  have hJ_lt : J < K.map f := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [← Ideal.map_comap_of_surjective f hf J]
      exact Ideal.map_mono hJK
    · intro heq
      apply hxK
      rw [Ideal.mem_comap, heq]
      exact Ideal.mem_map_of_mem f hx
  have htop : K.map f = ⊤ := by
    by_contra hne
    exact hJ_lt.ne (hJ.eq_of_le hne hJ_lt.le)
  have h1 : (1 : S) ∈ K.map f := by rw [htop]; trivial
  have hker : RingHom.ker f ≤ K := by
    intro z hz
    apply hJK
    rw [Ideal.mem_comap, RingHom.mem_ker.mp hz]
    exact J.zero_mem
  have hcomap_eq : (K.map f).comap f = K :=
    le_antisymm (fun z hz => by
      rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective f hf] at hz
      rcases hz with ⟨w, hw, hfw⟩
      have hsub : z - w ∈ RingHom.ker f := by
        rw [RingHom.mem_ker, map_sub, hfw, sub_self]
      have := K.add_mem hw (hker hsub)
      simpa using this) Ideal.le_comap_map
  have h1K : (1 : R) ∈ (K.map f).comap f := by simpa using h1
  rwa [hcomap_eq] at h1K

private lemma map_isMaximal_of_surjective {R S : Type*} [CommRing R] [CommRing S]
    (f : R →+* S) (hf : Function.Surjective f) (P : Ideal R) (hP : P.IsMaximal)
    (hker : RingHom.ker f ≤ P) :
    (P.map f).IsMaximal := by
  have hcomap : (P.map f).comap f = P := by
    rw [Ideal.comap_map_of_surjective f hf]
    exact sup_eq_left.mpr hker
  rw [Ideal.isMaximal_iff]
  refine ⟨fun h1 => hP.ne_top (by
    rw [← hcomap]
    exact (Ideal.eq_top_iff_one _).mpr (by simpa using h1)), ?_⟩
  intro K y hPK hyK hy
  rcases hf y with ⟨x, rfl⟩
  have hP_lt : P < K.comap f := by
    refine lt_of_le_of_ne ?_ ?_
    · rw [← hcomap]
      exact Ideal.comap_mono hPK
    · intro heq
      apply hyK
      exact Ideal.mem_map_of_mem f (heq ▸ (Ideal.mem_comap.mpr hy))
  have htop : K.comap f = ⊤ := by
    by_contra hne
    exact hP_lt.ne (hP.eq_of_le hne hP_lt.le)
  have h1 : (1 : R) ∈ K.comap f := by rw [htop]; trivial
  simpa using h1

private lemma comap_ne_bot_of_finite_maximal (I : Ideal ZXY) [Module.Finite ℤ (ZXY ⧸ I)]
    (P : Ideal ZXY) (hIP : I ≤ P) (hP : P.IsMaximal) :
    P.comap (algebraMap ℤ ZXY) ≠ ⊥ := by
  intro hbot
  let F := ZXY ⧸ P
  let : Field F := Ideal.Quotient.field P
  have : Module.Finite ℤ F := by
    let φ : (ZXY ⧸ I) →ₗ[ℤ] F :=
      { toFun := Ideal.Quotient.factor hIP
        map_add' := map_add _
        map_smul' := fun r x => map_zsmul (Ideal.Quotient.factor hIP) r x }
    exact Module.Finite.of_surjective φ (Ideal.Quotient.factor_surjective hIP)
  have h2ne : (2 : F) ≠ 0 := by
    intro h2
    have h2P : (2 : ZXY) ∈ P := (Ideal.Quotient.eq_zero_iff_mem).mp h2
    have h2bot : (2 : ℤ) ∈ P.comap (algebraMap ℤ ZXY) := by
      simpa using h2P
    rw [hbot, Ideal.mem_bot] at h2bot
    omega
  have hint : IsIntegral ℤ ((2 : F)⁻¹) := Algebra.IsIntegral.isIntegral _
  rcases hint with ⟨g, hg_monic, hg_eval⟩
  rw [Polynomial.eval₂_eq_sum_range] at hg_eval
  set m := g.natDegree
  have hmul : (∑ i ∈ Finset.range (m + 1), algebraMap ℤ F (g.coeff i) * ((2 : F)⁻¹) ^ i) * (2 : F) ^ m = 0 := by
    rw [hg_eval, zero_mul]
  rw [Finset.sum_mul] at hmul
  have hterm : ∀ i ∈ Finset.range (m + 1),
      algebraMap ℤ F (g.coeff i) * ((2 : F)⁻¹) ^ i * (2 : F) ^ m =
        algebraMap ℤ F (g.coeff i * (2 : ℤ) ^ (m - i)) := by
    intro i hi
    rw [Finset.mem_range] at hi
    have him : i ≤ m := by omega
    rw [map_mul, map_pow, map_ofNat, mul_assoc]
    congr 1
    have hpow : (2 : F) ^ m = (2 : F) ^ i * (2 : F) ^ (m - i) := by
      rw [← pow_add, Nat.add_sub_of_le him]
    rw [hpow, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ h2ne, one_pow, one_mul]
  have hsum : algebraMap ℤ F (∑ i ∈ Finset.range (m + 1), g.coeff i * (2 : ℤ) ^ (m - i)) = 0 := by
    rw [map_sum]
    rw [← hmul]
    exact Finset.sum_congr rfl (fun i hi => (hterm i hi).symm)
  set N : ℤ := ∑ i ∈ Finset.range (m + 1), g.coeff i * (2 : ℤ) ^ (m - i)
  have hNP : (N : ZXY) ∈ P := by
    have h0 : (Ideal.Quotient.mk P) (algebraMap ℤ ZXY N) = 0 := by
      simpa [F] using hsum
    exact Ideal.Quotient.eq_zero_iff_mem.mp h0
  have hN0 : N = 0 := by
    have hNbot : N ∈ P.comap (algebraMap ℤ ZXY) := hNP
    rw [hbot, Ideal.mem_bot] at hNbot
    exact hNbot
  have hmod : N % 2 = 1 := by
    have hsplit : N = (∑ i ∈ Finset.range m, g.coeff i * (2 : ℤ) ^ (m - i)) + g.coeff m * (2 : ℤ) ^ (m - m) :=
      Finset.sum_range_succ _ m
    have hdvd : (2 : ℤ) ∣ ∑ i ∈ Finset.range m, g.coeff i * (2 : ℤ) ^ (m - i) := by
      apply Finset.dvd_sum
      intro i hi
      rw [Finset.mem_range] at hi
      have hpos : m - i = (m - i - 1) + 1 := by omega
      rw [hpos, pow_succ]
      exact dvd_mul_of_dvd_right (dvd_mul_left _ _) _
    rcases hdvd with ⟨k, hk⟩
    have hlead : g.coeff m = 1 := hg_monic.leadingCoeff
    rw [hsplit, hk, Nat.sub_self, pow_zero, mul_one, hlead]
    omega
  omega

end OMA.S_mo_127212

open OMA.S_mo_127212 in
theorem OMA.solution : type_of% @OMA.S_mo_127212.main := by
  constructor
  · intro P
    constructor
    · intro hP
      by_cases hbot : P.comap (algebraMap ℤ ZXY) = ⊥
      · exact Or.inl (generic_prime_of_comap_bot hP hbot)
      · rcases prime_of_comap_ne_bot hP hbot with ⟨p, hp, hCp⟩
        have hsurj := toFiber_surjective hp
        have hker := ker_toFiber_le hCp
        refine Or.inr ⟨p, hp, P.map (toFiber p), ?_, ?_⟩
        · exact Ideal.map_isPrime_of_surjective hsurj hker
        · rw [Ideal.comap_map_of_surjective _ hsurj]
          exact sup_eq_left.mpr hker
    · rintro (⟨J, hJ, rfl⟩ | ⟨p, _, J, hJ, rfl⟩)
      · exact hJ.comap _
      · exact hJ.comap _
  · intro I _ P
    constructor
    · rintro ⟨hIP, hP⟩
      have hne := comap_ne_bot_of_finite_maximal I P hIP hP
      rcases prime_of_comap_ne_bot hP.isPrime hne with ⟨p, hp, hCp⟩
      have hsurj := toFiber_surjective hp
      have hker := ker_toFiber_le hCp
      refine ⟨p, hp, P.map (toFiber p), ?_, ?_, ?_⟩
      · exact map_isMaximal_of_surjective (toFiber p) hsurj P hP hker
      · exact Ideal.map_mono hIP
      · rw [Ideal.comap_map_of_surjective _ hsurj]
        exact sup_eq_left.mpr hker
    · rintro ⟨p, hp, J, hJ, hIJ, rfl⟩
      refine ⟨Ideal.map_le_iff_le_comap.mp hIJ, ?_⟩
      exact comap_isMaximal_of_surjective (toFiber p) (toFiber_surjective hp) J hJ
