import OMAStatements.S_mo_112662

/-! Proof via the Wronskian argument for bivariate Mason–Stothers (cf. desk notes of
@coulterj, https://mathoverflow.net/questions/112662): `abc · U_i = rad(abc) · W_i` with
`W_i = b ∂ᵢa - a ∂ᵢb`; degree bounds make `U_i` small, and every prime `f ∣ abc` is an
eigenvector of `D = U_x ∂_y - U_y ∂_x`, which forces `U = 0`, hence `abc` constant. -/

namespace OMA.S_mo_112662
open MvPolynomial

lemma dvd_rad_mul_pderiv (z : Poly) (i : Fin 2) : z ∣ rad z * pderiv i z := by
  unfold rad
  let _ : StrongNormalizationMonoid Poly := UniqueFactorizationMonoid.strongNormalizationMonoid
  induction z using UniqueFactorizationMonoid.induction_on_coprime with
  | h0 => simp
  | h1 hu => exact hu.dvd
  | hpr n hp =>
    rename_i p
    rcases n with _ | k
    · simp
    · rw [UniqueFactorizationMonoid.radical_pow_of_prime hp (by omega), normalize_apply,
        Derivation.leibniz_pow]
      refine ⟨↑(normUnit p) * ((k + 1 : ℕ) : Poly) * pderiv i p, ?_⟩
      simp only [smul_eq_mul, Nat.add_sub_cancel, nsmul_eq_mul]
      ring
  | hcp hc hx hy =>
    rw [UniqueFactorizationMonoid.radical_mul hc, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
    rename_i x y
    obtain ⟨u, hu⟩ := hx
    obtain ⟨v, hv⟩ := hy
    refine ⟨v * UniqueFactorizationMonoid.radical x + u * UniqueFactorizationMonoid.radical y, ?_⟩
    linear_combination (UniqueFactorizationMonoid.radical x * x) * hv +
      (UniqueFactorizationMonoid.radical y * y) * hu

lemma totalDegree_pderiv_lt (p : Poly) (i : Fin 2) (h : pderiv i p ≠ 0) :
    (pderiv i p).totalDegree < p.totalDegree := by
  have key : ∀ m ∈ (pderiv i p).support, (m.sum fun _ e => e) + 1 ≤ p.totalDegree := by
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have hm' : m + Finsupp.single i 1 ∈ p.support := by
      rw [mem_support_iff]; intro h0; apply hm; rw [h0, zero_mul]
    have := le_totalDegree hm'
    rwa [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl), Finsupp.sum_single_index rfl]
      at this
  obtain ⟨m, hm⟩ : (pderiv i p).support.Nonempty := by
    rw [Finset.nonempty_iff_ne_empty, Ne, support_eq_empty]; exact h
  have h1 := key m hm
  have : (pderiv i p).totalDegree ≤ p.totalDegree - 1 := by
    apply Finset.sup_le
    intro m' hm'
    have := key m' hm'
    omega
  omega

lemma eq_C_of_pderiv (p : Poly) (h0 : pderiv 0 p = 0) (h1 : pderiv 1 p = 0) :
    p = C (p.coeff 0) := by
  ext m
  rw [coeff_C]
  split_ifs with hm
  · rw [hm]
  · have : ∃ i, m i ≠ 0 := by
      by_contra hc
      push Not at hc
      exact hm (by ext j; simp [hc j])
    obtain ⟨i, hi⟩ := this
    have hpi : pderiv i p = 0 := by fin_cases i <;> assumption
    have hmm : m = (m - Finsupp.single i 1) + Finsupp.single i 1 := by
      ext j
      by_cases hj : j = i
      · subst hj; simp; omega
      · simp [Ne.symm hj]
    have := coeff_pderiv (i := i) p (m - Finsupp.single i 1)
    rw [hpi, ← hmm, coeff_zero] at this
    have hne : (((m - Finsupp.single i 1 : Fin 2 →₀ ℕ) i : ℕ) : ℤ) + 1 ≠ 0 := by positivity
    exact (mul_eq_zero.mp this.symm).resolve_right hne

lemma local_key (p q s R Ux Uy ε f g : Poly) (n : ℕ) (hf : Prime f) (hp : p = f ^ (n + 1) * g)
    (hg : ¬ f ∣ g) (hq : ¬ f ∣ q) (hs : ¬ f ∣ s) (hR : f ∣ R)
    (hx : p * q * s * Ux = R * (ε * (q * pderiv 0 p - p * pderiv 0 q)))
    (hy : p * q * s * Uy = R * (ε * (q * pderiv 1 p - p * pderiv 1 q))) :
    f ∣ Ux * pderiv 1 f - Uy * pderiv 0 f := by
  subst hp
  simp only [Derivation.leibniz, Derivation.leibniz_pow, smul_eq_mul, nsmul_eq_mul,
    Nat.add_sub_cancel] at hx hy
  set H := (q * pderiv 0 g - g * pderiv 0 q) * pderiv 1 f -
    (q * pderiv 1 g - g * pderiv 1 q) * pderiv 0 f
  have hE : f ^ (n + 1) * (g * q * s * (Ux * pderiv 1 f - Uy * pderiv 0 f)) =
      f ^ (n + 1) * (R * ε * H) := by
    linear_combination pderiv 1 f * hx - pderiv 0 f * hy
  have hf0 : f ^ (n + 1) ≠ 0 := pow_ne_zero _ hf.ne_zero
  have hE' := mul_left_cancel₀ hf0 hE
  have : f ∣ g * q * s * (Ux * pderiv 1 f - Uy * pderiv 0 f) := by
    rw [hE']; exact Dvd.dvd.mul_right (Dvd.dvd.mul_right hR _) _
  rcases hf.dvd_or_dvd this with h | h
  · rcases hf.dvd_or_dvd h with h | h
    · rcases hf.dvd_or_dvd h with h | h
      · exact absurd h hg
      · exact absurd h hq
    · exact absurd h hs
  · exact h

lemma relPrime_of_add (a b c : Poly) (hab : IsRelPrime a b) (hc : a + b = c) :
    IsRelPrime a c ∧ IsRelPrime b c := by
  constructor
  · intro d hda hdc
    exact hab hda (by rw [show b = c - a by rw [← hc]; ring]; exact dvd_sub hdc hda)
  · intro d hdb hdc
    exact hab (by rw [show a = c - b by rw [← hc]; ring]; exact dvd_sub hdc hdb) hdb

lemma rad_mul3 (a b c : Poly) (hab : IsRelPrime a b) (hc : a + b = c) :
    rad (a * b * c) = rad a * rad b * rad c := by
  obtain ⟨hac, hbc⟩ := relPrime_of_add a b c hab hc
  unfold rad
  let _ : StrongNormalizationMonoid Poly := UniqueFactorizationMonoid.strongNormalizationMonoid
  rw [UniqueFactorizationMonoid.radical_mul (IsRelPrime.mul_left hac hbc),
    UniqueFactorizationMonoid.radical_mul hab]

lemma exists_U (a b c : Poly) (hab : IsRelPrime a b) (hc : a + b = c) (i : Fin 2) :
    ∃ U, a * b * c * U = rad (a * b * c) * (b * pderiv i a - a * pderiv i b) := by
  obtain ⟨hac, hbc⟩ := relPrime_of_add a b c hab hc
  rw [rad_mul3 a b c hab hc]
  have ha := dvd_rad_mul_pderiv a i
  have hb := dvd_rad_mul_pderiv b i
  have hcc := dvd_rad_mul_pderiv c i
  set W := b * pderiv i a - a * pderiv i b
  have h1 : a ∣ rad a * W := by
    have : rad a * W = b * (rad a * pderiv i a) - a * (rad a * pderiv i b) := by ring
    rw [this]; exact dvd_sub (dvd_mul_of_dvd_right ha _) (dvd_mul_right _ _)
  have h2 : b ∣ rad b * W := by
    have : rad b * W = b * (rad b * pderiv i a) - a * (rad b * pderiv i b) := by ring
    rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hb _)
  have h3 : c ∣ rad c * W := by
    have hd : pderiv i b = pderiv i c - pderiv i a := by rw [← hc, map_add]; ring
    have : rad c * W = c * (rad c * pderiv i a) - a * (rad c * pderiv i c) := by
      simp only [W]; rw [hd, show b = c - a by rw [← hc]; ring]; ring
    rw [this]; exact dvd_sub (dvd_mul_right _ _) (dvd_mul_of_dvd_right hcc _)
  have : a * b * c ∣ rad a * rad b * rad c * W := by
    apply IsRelPrime.mul_dvd (IsRelPrime.mul_left hac hbc)
    · apply IsRelPrime.mul_dvd hab
      · obtain ⟨k, hk⟩ := h1; exact ⟨k * rad b * rad c, by linear_combination (rad b * rad c) * hk⟩
      · obtain ⟨k, hk⟩ := h2; exact ⟨k * rad a * rad c, by linear_combination (rad a * rad c) * hk⟩
    · obtain ⟨k, hk⟩ := h3; exact ⟨k * rad a * rad b, by linear_combination (rad a * rad b) * hk⟩
  obtain ⟨U, hU⟩ := this
  exact ⟨U, hU.symm⟩

lemma pow_split (z f : Poly) (hz : z ≠ 0) (hf : Prime f) (hd : f ∣ z) :
    ∃ n g, z = f ^ (n + 1) * g ∧ ¬ f ∣ g := by
  obtain ⟨n, g, hg, hzg⟩ := WfDvdMonoid.max_power_factor hz hf.irreducible
  rcases n with _ | n
  · simp at hzg; subst hzg; exact absurd hd hg
  · exact ⟨n, g, hzg, hg⟩

lemma dvd_rad_of_prime (z f : Poly) (hz : z ≠ 0) (hf : Prime f) (hd : f ∣ z) : f ∣ rad z := by
  unfold rad
  let _ : StrongNormalizationMonoid Poly := UniqueFactorizationMonoid.strongNormalizationMonoid
  exact (UniqueFactorizationMonoid.dvd_radical_iff_of_irreducible hf.irreducible hz).mpr hd

lemma prime_key (a b c Ux Uy : Poly) (hab : IsRelPrime a b) (hc : a + b = c)
    (h0 : a * b * c ≠ 0)
    (hx : a * b * c * Ux = rad (a * b * c) * (b * pderiv 0 a - a * pderiv 0 b))
    (hy : a * b * c * Uy = rad (a * b * c) * (b * pderiv 1 a - a * pderiv 1 b))
    (f : Poly) (hf : Prime f) (hfd : f ∣ a * b * c) :
    f ∣ Ux * pderiv 1 f - Uy * pderiv 0 f := by
  obtain ⟨hac, hbc⟩ := relPrime_of_add a b c hab hc
  have hR := dvd_rad_of_prime _ f h0 hf hfd
  have ha0 : a ≠ 0 := by intro h; apply h0; simp [h]
  have hb0 : b ≠ 0 := by intro h; apply h0; simp [h]
  have hc0 : c ≠ 0 := by intro h; apply h0; simp [h]
  have hnu := hf.not_isUnit
  rcases hf.dvd_or_dvd hfd with h | h
  · rcases hf.dvd_or_dvd h with h | h
    · obtain ⟨n, g, hg, hng⟩ := pow_split a f ha0 hf h
      exact local_key a b c _ Ux Uy 1 f g n hf hg hng (fun h' => hnu (hab h h'))
        (fun h' => hnu (hac h h')) hR (by linear_combination hx) (by linear_combination hy)
    · obtain ⟨n, g, hg, hng⟩ := pow_split b f hb0 hf h
      exact local_key b a c _ Ux Uy (-1) f g n hf hg hng (fun h' => hnu (hab h' h))
        (fun h' => hnu (hbc h h')) hR (by linear_combination hx) (by linear_combination hy)
  · obtain ⟨n, g, hg, hng⟩ := pow_split c f hc0 hf h
    subst hc
    refine local_key (a + b) a b _ Ux Uy (-1) f g n hf hg hng (fun h' => hnu (hac h' h))
      (fun h' => hnu (hbc h' h)) hR ?_ ?_
    · simp only [map_add]; linear_combination hx
    · simp only [map_add]; linear_combination hy

lemma deg_mul_pderiv_le (U f : Poly) (i : Fin 2) (hU : U.totalDegree ≤ 1) :
    (U * pderiv i f).totalDegree ≤ f.totalDegree := by
  by_cases h : pderiv i f = 0
  · simp [h]
  · have := totalDegree_pderiv_lt f i h
    have := totalDegree_mul U (pderiv i f)
    omega

lemma eigen_prime (Ux Uy f : Poly) (hx : Ux.totalDegree ≤ 1) (hy : Uy.totalDegree ≤ 1)
    (hf : f ≠ 0) (hd : f ∣ Ux * pderiv 1 f - Uy * pderiv 0 f) :
    ∃ t, Ux * pderiv 1 f - Uy * pderiv 0 f = C t * f := by
  obtain ⟨h, hh⟩ := hd
  by_cases h0 : h = 0
  · exact ⟨0, by rw [hh, h0]; simp⟩
  · have hdeg : (Ux * pderiv 1 f - Uy * pderiv 0 f).totalDegree ≤ f.totalDegree :=
      (totalDegree_sub _ _).trans (max_le (deg_mul_pderiv_le _ _ _ hx) (deg_mul_pderiv_le _ _ _ hy))
    rw [hh, totalDegree_mul_of_isDomain hf h0] at hdeg
    have : h.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at this
    exact ⟨h.coeff 0, by rw [hh, ← this, mul_comm]⟩

lemma eigen_dvd (N Ux Uy : Poly) (hN : N ≠ 0) (hx : Ux.totalDegree ≤ 1)
    (hy : Uy.totalDegree ≤ 1)
    (hkey : ∀ f, Prime f → f ∣ N → f ∣ Ux * pderiv 1 f - Uy * pderiv 0 f) :
    ∀ z, z ∣ N → ∃ t, Ux * pderiv 1 z - Uy * pderiv 0 z = C t * z := by
  intro z
  induction z using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => intro h; exact absurd (zero_dvd_iff.mp h) hN
  | h₂ z hz =>
    intro _
    obtain ⟨w, hw⟩ := hz.exists_right_inv
    have hz0 : z ≠ 0 := by rintro rfl; simp at hw
    have hw0 : w ≠ 0 := by rintro rfl; simp at hw
    have := congrArg totalDegree hw
    rw [totalDegree_mul_of_isDomain hz0 hw0, totalDegree_one] at this
    have hz' : z.totalDegree = 0 := by omega
    rw [totalDegree_eq_zero_iff_eq_C] at hz'
    exact ⟨0, by rw [hz']; simp⟩
  | h₃ a p ha hp ih =>
    intro hd
    obtain ⟨t, ht⟩ := ih (dvd_of_mul_left_dvd hd)
    obtain ⟨s, hs⟩ := eigen_prime Ux Uy p hx hy hp.ne_zero (hkey p hp (dvd_of_mul_right_dvd hd))
    refine ⟨s + t, ?_⟩
    simp only [Derivation.leibniz, smul_eq_mul, map_add]
    linear_combination p * ht + a * hs

lemma deg_U (a b c U R : Poly) (i : Fin 2)
    (hU : a * b * c * U = R * (b * pderiv i a - a * pderiv i b)) (h0 : a * b * c ≠ 0)
    (hU0 : U ≠ 0) : c.totalDegree + U.totalDegree + 1 ≤ R.totalDegree := by
  have ha0 : a ≠ 0 := by intro h; apply h0; simp [h]
  have hb0 : b ≠ 0 := by intro h; apply h0; simp [h]
  have hc0 : c ≠ 0 := by intro h; apply h0; simp [h]
  have hL : a * b * c * U ≠ 0 := mul_ne_zero h0 hU0
  rw [hU] at hL
  have hR0 : R ≠ 0 := left_ne_zero_of_mul hL
  have hW0 := right_ne_zero_of_mul hL
  have e := congrArg totalDegree hU
  rw [totalDegree_mul_of_isDomain h0 hU0, totalDegree_mul_of_isDomain hR0 hW0,
    totalDegree_mul_of_isDomain (mul_ne_zero ha0 hb0) hc0,
    totalDegree_mul_of_isDomain ha0 hb0] at e
  have t1 : b * pderiv i a = 0 ∨
      (b * pderiv i a).totalDegree + 1 ≤ a.totalDegree + b.totalDegree := by
    by_cases h : pderiv i a = 0
    · left; simp [h]
    · right
      have := totalDegree_pderiv_lt a i h
      rw [totalDegree_mul_of_isDomain hb0 h]; omega
  have t2 : a * pderiv i b = 0 ∨
      (a * pderiv i b).totalDegree + 1 ≤ a.totalDegree + b.totalDegree := by
    by_cases h : pderiv i b = 0
    · left; simp [h]
    · right
      have := totalDegree_pderiv_lt b i h
      rw [totalDegree_mul_of_isDomain ha0 h]; omega
  have hW : (b * pderiv i a - a * pderiv i b).totalDegree + 1 ≤ a.totalDegree + b.totalDegree := by
    rcases t1 with t1 | t1 <;> rcases t2 with t2 | t2
    · exact absurd (by rw [t1, t2, sub_zero]) hW0
    · rw [t1, zero_sub, totalDegree_neg]; exact t2
    · rw [t2, sub_zero]; exact t1
    · have := totalDegree_sub (b * pderiv i a) (a * pderiv i b)
      omega
  omega

lemma W_zero_const (a b c : Poly) (hab : IsRelPrime a b) (hc : a + b = c)
    (h0 : a * b * c ≠ 0)
    (hx : b * pderiv 0 a - a * pderiv 0 b = 0) (hy : b * pderiv 1 a - a * pderiv 1 b = 0) :
    ∃ n, a * b * c = C n := by
  have ha0 : a ≠ 0 := by intro h; apply h0; simp [h]
  have hb0 : b ≠ 0 := by intro h; apply h0; simp [h]
  have kill : ∀ (p q : Poly), IsRelPrime p q → p ≠ 0 → ∀ i : Fin 2,
      q * pderiv i p - p * pderiv i q = 0 → pderiv i p = 0 := by
    intro p q hpq hp0 i h
    have : p ∣ q * pderiv i p := ⟨pderiv i q, by linear_combination h⟩
    have hd := hpq.dvd_of_dvd_mul_left this
    by_contra hne
    have := totalDegree_le_of_dvd_of_isDomain hd hne
    have := totalDegree_pderiv_lt p i hne
    omega
  have a0 := kill a b hab ha0 0 hx
  have a1 := kill a b hab ha0 1 hy
  have b0 := kill b a hab.symm hb0 0 (by linear_combination -hx)
  have b1 := kill b a hab.symm hb0 1 (by linear_combination -hy)
  rw [← hc, eq_C_of_pderiv a a0 a1, eq_C_of_pderiv b b0 b1]
  exact ⟨a.coeff 0 * b.coeff 0 * (a.coeff 0 + b.coeff 0), by simp⟩

lemma C_of_deg_zero (U : Poly) (h : U.totalDegree ≤ 0) : U = C (U.coeff 0) :=
  totalDegree_eq_zero_iff_eq_C.mp (by omega)

lemma deg_U_le (a b c U R : Poly) (i : Fin 2) (d : ℕ)
    (hU : a * b * c * U = R * (b * pderiv i a - a * pderiv i b)) (h0 : a * b * c ≠ 0)
    (hR : R.totalDegree = c.totalDegree + d + 1) : U.totalDegree ≤ d := by
  by_cases hU0 : U = 0
  · simp [hU0]
  · have := deg_U a b c U R i hU h0 hU0; omega

lemma not_dvd_C (F : Poly) (n : ℤ) (hn : n ≠ 0) (h : F ∣ C n)
    (p q : Fin 2 → ℤ) (hpq : eval p F ≠ eval q F) : False := by
  have := totalDegree_le_of_dvd_of_isDomain h (by simpa using hn)
  rw [totalDegree_C] at this
  have hF := C_of_deg_zero F this
  apply hpq
  rw [hF]; simp

theorem core (a b c : Poly) (h0 : a * b * c ≠ 0) (hab : IsRelPrime a b) (hc : a + b = c) :
    (X 0 * X 1 ∣ rad (a * b * c) → (rad (a * b * c)).totalDegree ≠ c.totalDegree + 1) ∧
    (X 0 * X 1 * (X 0 ^ 2 - X 1 ^ 2 - 1) ∣ rad (a * b * c) →
      ¬ (X 0 ^ 2 - X 1 ^ 2 - 1 : Poly) ∣ c → (rad (a * b * c)).totalDegree ≠ c.totalDegree + 2) ∧
    (∀ k : ℤ, positiveRankQuartic k → X 0 ^ 4 + C k * X 1 ^ 4 ∣ a * b * c →
      (rad (a * b * c)).totalDegree ≠ c.totalDegree + 1) := by
  obtain ⟨Ux, hx⟩ := exists_U a b c hab hc 0
  obtain ⟨Uy, hy⟩ := exists_U a b c hab hc 1
  have hRd : rad (a * b * c) ∣ a * b * c := by
    unfold rad
    let _ : StrongNormalizationMonoid Poly := UniqueFactorizationMonoid.strongNormalizationMonoid
    exact UniqueFactorizationMonoid.radical_dvd_self
  have hR0 : rad (a * b * c) ≠ 0 := by rintro h; rw [h, zero_dvd_iff] at hRd; exact h0 hRd
  have hkey := prime_key a b c Ux Uy hab hc h0 hx hy
  have fin : Ux = 0 → Uy = 0 → ∃ n, n ≠ 0 ∧ a * b * c = C n := by
    intro h1 h2
    rw [h1, mul_zero] at hx; rw [h2, mul_zero] at hy
    obtain ⟨n, hn⟩ := W_zero_const a b c hab hc h0
      ((mul_eq_zero.mp hx.symm).resolve_left hR0) ((mul_eq_zero.mp hy.symm).resolve_left hR0)
    exact ⟨n, by rintro rfl; rw [map_zero] at hn; exact h0 hn, hn⟩
  have eig := fun (hdx : Ux.totalDegree ≤ 1) (hdy : Uy.totalDegree ≤ 1) =>
    eigen_dvd (a * b * c) Ux Uy h0 hdx hdy hkey
  refine ⟨?_, ?_, ?_⟩
  · intro hxy hdeg
    have dx := deg_U_le a b c Ux _ 0 0 hx h0 (by omega)
    have dy := deg_U_le a b c Uy _ 1 0 hy h0 (by omega)
    have hXY := hxy.trans hRd
    obtain ⟨t, ht⟩ := eig (by omega) (by omega) (X 0) (dvd_of_mul_right_dvd hXY)
    obtain ⟨s, hs⟩ := eig (by omega) (by omega) (X 1) (dvd_of_mul_left_dvd hXY)
    rw [C_of_deg_zero Ux dx, C_of_deg_zero Uy dy] at ht hs
    simp [pderiv_X] at ht hs
    have e1 := congrArg (eval 0) ht
    have e2 := congrArg (eval 0) hs
    simp at e1 e2
    have hUx : Ux = 0 := by rw [C_of_deg_zero Ux dx, e2, C_0]
    have hUy : Uy = 0 := by rw [C_of_deg_zero Uy dy, e1, C_0]
    obtain ⟨n, hn, habc⟩ := fin hUx hUy
    rw [habc] at hXY
    exact not_dvd_C _ n hn hXY ![1, 1] 0 (by simp)
  · intro hxyc _ hdeg
    have dx := deg_U_le a b c Ux _ 0 1 hx h0 (by omega)
    have dy := deg_U_le a b c Uy _ 1 1 hy h0 (by omega)
    have hXYC := hxyc.trans hRd
    obtain ⟨t, ht⟩ := eig dx dy (X 0) (dvd_of_mul_right_dvd (dvd_of_mul_right_dvd hXYC))
    obtain ⟨s, hs⟩ := eig dx dy (X 1) (dvd_of_mul_left_dvd (dvd_of_mul_right_dvd hXYC))
    obtain ⟨r, hr⟩ := eig dx dy _ (dvd_of_mul_left_dvd hXYC)
    simp [pderiv_X] at ht hs
    have hUy : Uy = -((t : Poly) * X 0) := by linear_combination -ht
    have hUx : Ux = (s : Poly) * X 1 := by linear_combination hs
    rw [hUx, hUy] at hr
    simp [pderiv_X] at hr
    have e1 := congrArg (eval ![0, 0]) hr
    have e2 := congrArg (eval ![1, 0]) hr
    have e3 := congrArg (eval ![0, 1]) hr
    simp at e1 e2 e3
    have hUx0 : Ux = 0 := by rw [hUx, e3, e1]; simp
    have hUy0 : Uy = 0 := by rw [hUy, e2]; simp
    obtain ⟨n, hn, habc⟩ := fin hUx0 hUy0
    rw [habc] at hXYC
    exact not_dvd_C _ n hn hXYC ![2, 1] 0 (by simp)
  · intro k hk hF hdeg
    have dx := deg_U_le a b c Ux _ 0 0 hx h0 (by omega)
    have dy := deg_U_le a b c Uy _ 1 0 hy h0 (by omega)
    obtain ⟨r, hr⟩ := eig (by omega) (by omega) _ hF
    rw [C_of_deg_zero Ux dx, C_of_deg_zero Uy dy] at hr
    simp [pderiv_X] at hr
    have e1 := congrArg (eval ![1, 0]) hr
    have e2 := congrArg (eval ![2, 0]) hr
    have e3 := congrArg (eval ![0, 1]) hr
    simp at e1 e2 e3
    have hv : Uy.coeff 0 = 0 := by linarith
    have hr0 : r = 0 := by linarith
    rw [hr0, zero_mul] at e3
    have hu : Ux.coeff 0 = 0 :=
      (mul_eq_zero.mp e3).resolve_right (by have := hk.1; omega)
    have hUx0 : Ux = 0 := by rw [C_of_deg_zero Ux dx, hu, C_0]
    have hUy0 : Uy = 0 := by rw [C_of_deg_zero Uy dy, hv, C_0]
    obtain ⟨n, hn, habc⟩ := fin hUx0 hUy0
    rw [habc] at hF
    exact not_dvd_C _ n hn hF ![1, 0] 0 (by simp)

end OMA.S_mo_112662

theorem OMA.solution : type_of% @OMA.S_mo_112662.main := by
  intro a b c h0 hab hc
  exact OMA.S_mo_112662.core a b c h0 hab hc
