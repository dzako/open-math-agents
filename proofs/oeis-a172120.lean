import OMAStatements.S_oeis_a172120
import Mathlib

open OMA.S_oeis_a172120 in
theorem OMA.adm_iff_a172120 (k a : ℕ) : Admissible k a ↔
    a ∈ (Finset.Icc 1 ((k - 1) / 2)).filter (fun a => Nat.gcd (Nat.gcd a (k - a)) k = 1) := by
  simp only [Admissible, Finset.mem_filter, Finset.mem_Icc]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨h1, by omega⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨h1, by omega, h3⟩

open OMA.S_oeis_a172120 in
theorem OMA.kernel_ge_a172120 (k a : ℕ) (h : Admissible k a) : 2 ≤ kernel k a := by
  obtain ⟨h1, h2, _⟩ := h
  have hN : 2 ≤ a * (k - a) * k := by
    have e1 : 2 ≤ a * (k - a) := by
      calc 2 = 1 * 2 := by norm_num
        _ ≤ a * (k - a) := Nat.mul_le_mul (by omega) (by omega)
    calc 2 = 2 * 1 := by norm_num
      _ ≤ a * (k - a) * k := Nat.mul_le_mul e1 (by omega)
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd (show a * (k - a) * k ≠ 1 by omega)
  have hmem : p ∈ (a * (k - a) * k).primeFactors :=
    Nat.mem_primeFactors.2 ⟨hp, hpd, by omega⟩
  have hpos : 0 < kernel k a := by
    unfold kernel
    exact Finset.prod_pos fun q hq => (Nat.prime_of_mem_primeFactors hq).pos
  have hle : p ≤ kernel k a := Nat.le_of_dvd hpos (Finset.dvd_prod_of_mem _ hmem)
  have := hp.two_le
  omega

open OMA.S_oeis_a172120 in
theorem OMA.q_le_iff_a172120 (k a x : ℕ) (ha : Admissible k a) (hx : Admissible k x) :
    quality k x ≤ quality k a ↔ kernel k a ≤ kernel k x := by
  have hk : (1 : ℝ) < k := by
    obtain ⟨h1, h2, _⟩ := ha
    exact_mod_cast (show 1 < k by omega)
  have hka := OMA.kernel_ge_a172120 k a ha
  have hkx := OMA.kernel_ge_a172120 k x hx
  have l1 : 0 < Real.log k := Real.log_pos hk
  have l2 : 0 < Real.log (kernel k a) :=
    Real.log_pos (by exact_mod_cast (show 1 < kernel k a by omega))
  have l3 : 0 < Real.log (kernel k x) :=
    Real.log_pos (by exact_mod_cast (show 1 < kernel k x by omega))
  unfold quality
  rw [div_le_div_iff_of_pos_left l1 l3 l2,
    Real.log_le_log_iff (by exact_mod_cast (show 0 < kernel k a by omega))
      (by exact_mod_cast (show 0 < kernel k x by omega)), Nat.cast_le]

open OMA.S_oeis_a172120 in
theorem OMA.solution : type_of% @OMA.S_oeis_a172120.main := by
  intro B k
  have hmem : ∀ a, a ∈ (Finset.Icc 1 ((k - 1) / 2)).filter
      (fun a => Nat.gcd (Nat.gcd a (k - a)) k = 1) ↔ Admissible k a :=
    fun a => (OMA.adm_iff_a172120 k a).symm
  set C := (Finset.Icc 1 ((k - 1) / 2)).filter
      (fun a => Nat.gcd (Nat.gcd a (k - a)) k = 1) with hC
  have hmin : ∀ a ∈ C, ((kernel k a : WithTop ℕ) = (C.image (kernel k)).min ↔
      ∀ x ∈ C, kernel k a ≤ kernel k x) := by
    intro a ha
    constructor
    · intro h x hx
      have h2 := Finset.min_le (Finset.mem_image_of_mem (kernel k) hx)
      rw [← h] at h2
      exact WithTop.coe_le_coe.1 h2
    · intro h
      apply le_antisymm
      · exact Finset.le_min fun y hy => by
          obtain ⟨x, hx, rfl⟩ := Finset.mem_image.1 hy
          exact WithTop.coe_le_coe.2 (h x hx)
      · exact Finset.min_le (Finset.mem_image_of_mem (kernel k) ha)
  simp only [termsThrough, List.mem_filter, List.mem_range, decide_eq_true_eq]
  rw [← hC]
  constructor
  · rintro ⟨hkB, hcard⟩
    refine ⟨by omega, ?_⟩
    obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 hcard
    rw [Finset.mem_filter] at ha hb
    refine ⟨a, b, hab, (hmem a).1 ha.1, (hmem b).1 hb.1, fun x hx => ⟨?_, ?_⟩⟩
    · rw [OMA.q_le_iff_a172120 k a x ((hmem a).1 ha.1) hx]
      exact (hmin a ha.1).1 ha.2 x ((hmem x).2 hx)
    · rw [OMA.q_le_iff_a172120 k b x ((hmem b).1 hb.1) hx]
      exact (hmin b hb.1).1 hb.2 x ((hmem x).2 hx)
  · rintro ⟨hkB, a, b, hab, ha, hb, hq⟩
    refine ⟨by omega, ?_⟩
    refine Finset.one_lt_card.2 ⟨a, ?_, b, ?_, hab⟩
    · rw [Finset.mem_filter]
      exact ⟨(hmem a).2 ha, (hmin a ((hmem a).2 ha)).2 fun x hx =>
        (OMA.q_le_iff_a172120 k a x ha ((hmem x).1 hx)).1 (hq x ((hmem x).1 hx)).1⟩
    · rw [Finset.mem_filter]
      exact ⟨(hmem b).2 hb, (hmin b ((hmem b).2 hb)).2 fun x hx =>
        (OMA.q_le_iff_a172120 k b x hb ((hmem x).1 hx)).1 (hq x ((hmem x).1 hx)).2⟩
