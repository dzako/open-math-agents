-- Credit: @longvvy
import OMAReductions.R_OpenQuantumProblem35_ame_12_6_open_R1
import Mathlib

/-!
# Proof of `OpenQuantumProblem35.ame_12_6_open.R1.H2`

Proves the qudit Heisenberg–Weyl character criterion (Scott 2004, Prop. 2;
Huber–Grassl 2020, Thm. 1) via discrete Fourier inversion on `(Fin m → Fin d)`.
-/

open scoped BigOperators
open OpenQuantumProblem35

namespace OMA_OQP35_R1_H2

/-- Equivalence splitting an `n`-qudit configuration into the first `m` and last `n - m` qudits. -/
private def splitEquiv {n d : ℕ} (m : ℕ) (hm : m ≤ n) :
    Config m d × Config (n - m) d ≃ Config n d where
  toFun p := combineFirst (n := n) (d := d) m hm p.1 p.2
  invFun x := (fun i => x (leftIndex hm i), fun i => x (rightIndex hm i))
  left_inv p :=
    Prod.ext
      (funext fun i => combineFirst_leftIndex (n := n) (d := d) hm p.1 p.2 i)
      (funext fun i => combineFirst_rightIndex (n := n) (d := d) hm p.1 p.2 i)
  right_inv x := funext fun j => by
    unfold combineFirst leftIndex rightIndex
    by_cases hj : j.1 < m
    · simp [hj]
    · simp only [hj, ↓reduceDIte]
      congr 1
      exact Fin.ext (Nat.add_sub_of_le (Nat.le_of_not_gt hj))

/-- Coordinatewise addition modulo `d` on `Config m d`. -/
private def addConfig {m d : ℕ} (hd : 0 < d) (u a : Config m d) : Config m d :=
  fun i => ⟨((u i).1 + (a i).1) % d, Nat.mod_lt _ hd⟩

/-- Coordinatewise difference `x - y` modulo `d` on `Config m d`. -/
private def subConfig {m d : ℕ} (hd : 0 < d) (x y : Config m d) : Config m d :=
  fun i => ⟨((x i).1 + (d - (y i).1)) % d, Nat.mod_lt _ hd⟩

private lemma addConfig_subConfig {m d : ℕ} (hd : 0 < d) (x y : Config m d) :
    addConfig hd y (subConfig hd x y) = x := by
  ext i
  simp only [addConfig, subConfig, Nat.add_mod_mod]
  have hy : (y i).1 < d := (y i).2
  have hx : (x i).1 < d := (x i).2
  have heq : (y i).1 + ((x i).1 + (d - (y i).1)) = (x i).1 + d := by omega
  rw [heq, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

private lemma addConfig_zero {m d : ℕ} (hd : 0 < d) (u : Config m d) :
    addConfig hd u (fun _ => ⟨0, hd⟩) = u := by
  ext i
  simp only [addConfig, add_zero]
  exact Nat.mod_eq_of_lt (u i).2

private lemma combineFirst_shift {n d m : ℕ} (hd : 0 < d) (hm : m ≤ n)
    (a u : Config m d) (z : Config (n - m) d) :
    (fun j : Fin n =>
      if hj : j.1 < m then
        ⟨((combineFirst (n := n) (d := d) m hm u z j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd⟩
      else combineFirst (n := n) (d := d) m hm u z j) =
    combineFirst (n := n) (d := d) m hm (addConfig hd u a) z := by
  ext j
  by_cases hj : j.1 < m
  · simp [combineFirst, addConfig, hj]
  · simp [combineFirst, hj]

/-- One-dimensional Weyl character `exp(2πi * b * u / d)`. -/
private noncomputable def char1 (d : ℕ) (b u : Fin d) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (((b.1 * u.1 : ℕ) : ℂ)) / (d : ℂ))

/-- Multi-qudit Weyl character `∏ i, exp(2πi * b_i * u_i / d)`. -/
private noncomputable def charM {m d : ℕ} (b u : Config m d) : ℂ :=
  ∏ i : Fin m, char1 d (b i) (u i)

private lemma char1_mul_inv (d : ℕ) (b u v : Fin d) :
    char1 d b u * (char1 d b v)⁻¹ =
      (Complex.exp (2 * Real.pi * Complex.I * ((u.1 : ℂ) - (v.1 : ℂ)) / (d : ℂ))) ^ b.1 := by
  unfold char1
  rw [← Complex.exp_neg, ← Complex.exp_add, ← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

private lemma sum_char1_mul_inv {d : ℕ} (hd : 2 ≤ d) (u v : Fin d) :
    ∑ b : Fin d, char1 d b u * (char1 d b v)⁻¹ = if u = v then (d : ℂ) else 0 := by
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((u.1 : ℂ) - (v.1 : ℂ)) / (d : ℂ))
  have hterm : ∀ b : Fin d, char1 d b u * (char1 d b v)⁻¹ = ζ ^ b.1 :=
    fun b => char1_mul_inv d b u v
  simp_rw [hterm]
  rw [Fin.sum_univ_eq_sum_range (fun k => ζ ^ k) d]
  by_cases huv : u = v
  · subst huv
    have hζ : ζ = 1 := by simp [ζ]
    simp [hζ]
  · simp only [huv, ↓reduceIte]
    have hd_ne : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hζ_pow : ζ ^ d = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have harg : (d : ℂ) * (2 * Real.pi * Complex.I * ((u.1 : ℂ) - (v.1 : ℂ)) / (d : ℂ)) =
          (((u.1 : ℤ) - (v.1 : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        push_cast
        field_simp [hd_ne]
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I ((u.1 : ℤ) - (v.1 : ℤ))
    have hζ_ne : ζ ≠ 1 := by
      intro h1
      rw [Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        refine mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero
        exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
      have hratio : ((u.1 : ℂ) - (v.1 : ℂ)) / (d : ℂ) = (k : ℂ) := by
        apply mul_left_cancel₀ h2piI
        calc (2 * Real.pi * Complex.I) * (((u.1 : ℂ) - (v.1 : ℂ)) / (d : ℂ))
            = 2 * Real.pi * Complex.I * ((u.1 : ℂ) - (v.1 : ℂ)) / (d : ℂ) := by ring
          _ = (k : ℂ) * (2 * Real.pi * Complex.I) := hk
          _ = (2 * Real.pi * Complex.I) * (k : ℂ) := by ring
      have hC : ((u.1 : ℂ) - (v.1 : ℂ)) = (k : ℂ) * (d : ℂ) := (div_eq_iff hd_ne).mp hratio
      have hZ : (u.1 : ℤ) - (v.1 : ℤ) = k * (d : ℤ) := by
        exact_mod_cast hC
      have hu : (u.1 : ℤ) < d := by exact_mod_cast u.2
      have hv : (v.1 : ℤ) < d := by exact_mod_cast v.2
      have hne_val : (u.1 : ℤ) ≠ (v.1 : ℤ) := fun h => huv (Fin.ext (by omega))
      have hk0 : k ≠ 0 := by
        intro hk0
        rw [hk0, zero_mul] at hZ
        omega
      rcases lt_or_gt_of_ne hk0 with hkneg | hkpos
      · have : k ≤ -1 := by omega
        nlinarith
      · have : 1 ≤ k := by omega
        nlinarith
    have hgeom : (∑ k ∈ Finset.range d, ζ ^ k) * (ζ - 1) = ζ ^ d - 1 := geom_sum_mul ζ d
    rw [hζ_pow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right (sub_ne_zero.mpr hζ_ne)

private lemma sum_charM_mul_inv {m d : ℕ} (hd : 2 ≤ d) (u y : Config m d) :
    ∑ b : Config m d, charM b u * (charM b y)⁻¹ =
      if u = y then (d : ℂ) ^ m else 0 := by
  have hfact : ∀ b : Config m d,
      charM b u * (charM b y)⁻¹ = ∏ i : Fin m, (char1 d (b i) (u i) * (char1 d (b i) (y i))⁻¹) := by
    intro b
    unfold charM
    rw [← Finset.prod_inv_distrib, ← Finset.prod_mul_distrib]
  simp_rw [hfact]
  rw [← Fintype.prod_sum (fun i b => char1 d b (u i) * (char1 d b (y i))⁻¹)]
  simp_rw [sum_char1_mul_inv hd]
  by_cases huy : u = y
  · subst huy
    simp
  · simp only [huy, ↓reduceIte]
    have hex : ∃ i : Fin m, u i ≠ y i := by
      by_contra h
      push Not at h
      exact huy (funext h)
    obtain ⟨i, hi⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

private lemma weyl_eq_reduced_sum {n d m : ℕ} (hd : 2 ≤ d) (hm : m ≤ n)
    (ψ : StateVector n d) (a b : Config m d) :
    (∑ x : Config n d,
      star (ψ x) *
        (∏ i : Fin m,
          Complex.exp (2 * Real.pi * Complex.I *
            (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) *
        ψ (fun j =>
          if hj : j.1 < m then
            ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ (by omega)⟩
          else x j)) =
    ∑ u : Config m d,
      charM b u * reducedDensityFirst (n := n) (d := d) m hm ψ (addConfig (by omega) u a) u := by
  have hdpos : 0 < d := by omega
  rw [← Equiv.sum_comp (splitEquiv (n := n) (d := d) m hm)]
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun u _ => ?_
  unfold reducedDensityFirst
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  simp only [splitEquiv, Equiv.coe_fn_mk, combineFirst_leftIndex]
  rw [combineFirst_shift hdpos hm a u z]
  unfold charM char1
  ring

private lemma trace_reduced_eq_one {n d m : ℕ} (hm : m ≤ n)
    (ψ : StateVector n d) (hψ : IsNormalized ψ) :
    ∑ u : Config m d, reducedDensityFirst (n := n) (d := d) m hm ψ u u = 1 := by
  rw [isNormalized_iff_norm_sq_eq_one] at hψ
  rw [EuclideanSpace.norm_sq_eq] at hψ
  have hsum : (∑ x : Config n d, ψ x * star (ψ x)) = 1 := by
    have hterm : ∀ x : Config n d, ψ x * star (ψ x) = ((‖ψ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hterm, ← Complex.ofReal_sum, hψ, Complex.ofReal_one]
  rw [← hsum, ← Equiv.sum_comp (splitEquiv (n := n) (d := d) m hm), Fintype.sum_prod_type]
  rfl

end OMA_OQP35_R1_H2

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_12_6_open_R1.H2 := by
  intro n d m hd hm ψ hnorm hWeyl
  have hdpos : 0 < d := by omega
  unfold HasMaximallyMixedFirstReduction
  ext x y
  rw [maximallyMixed_apply, card_config]
  let a : Config m d := OMA_OQP35_R1_H2.subConfig hdpos x y
  let zeroCfg : Config m d := fun _ => ⟨0, hdpos⟩
  have hinv_sum :
      (∑ b : Config m d,
        (OMA_OQP35_R1_H2.charM b y)⁻¹ *
          (∑ u : Config m d,
            OMA_OQP35_R1_H2.charM b u *
              reducedDensityFirst (n := n) (d := d) m hm ψ (OMA_OQP35_R1_H2.addConfig hdpos u a) u)) =
      (d : ℂ) ^ m * reducedDensityFirst (n := n) (d := d) m hm ψ x y := by
    have hswap :
        (∑ b : Config m d,
          (OMA_OQP35_R1_H2.charM b y)⁻¹ *
            (∑ u : Config m d,
              OMA_OQP35_R1_H2.charM b u *
                reducedDensityFirst (n := n) (d := d) m hm ψ (OMA_OQP35_R1_H2.addConfig hdpos u a) u)) =
        ∑ u : Config m d,
          reducedDensityFirst (n := n) (d := d) m hm ψ (OMA_OQP35_R1_H2.addConfig hdpos u a) u *
            (∑ b : Config m d, OMA_OQP35_R1_H2.charM b u * (OMA_OQP35_R1_H2.charM b y)⁻¹) := by
      simp_rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun u _ => ?_
      refine Finset.sum_congr rfl fun b _ => ?_
      ring
    rw [hswap]
    simp_rw [OMA_OQP35_R1_H2.sum_charM_mul_inv hd]
    rw [Finset.sum_eq_single y]
    · have hax : OMA_OQP35_R1_H2.addConfig hdpos y a = x :=
        OMA_OQP35_R1_H2.addConfig_subConfig hdpos x y
      simp only [↓reduceIte]
      rw [hax]
      ring
    · intro u _ huy
      simp [huy]
    · intro hy; exact (hy (Finset.mem_univ y)).elim
  have hdm_ne : ((d : ℂ) ^ m) ≠ 0 := pow_ne_zero m (Nat.cast_ne_zero.mpr (by omega))
  by_cases hxy : x = y
  · subst hxy
    simp only [↓reduceIte, Nat.cast_pow]
    have ha0 : a = zeroCfg := by
      ext i
      simp only [a, OMA_OQP35_R1_H2.subConfig, zeroCfg]
      have hx : (x i).1 < d := (x i).2
      have heq : (x i).1 + (d - (x i).1) = d := by omega
      rw [heq, Nat.mod_self]
    have hlhs :
        (∑ b : Config m d,
          (OMA_OQP35_R1_H2.charM b x)⁻¹ *
            (∑ u : Config m d,
              OMA_OQP35_R1_H2.charM b u *
                reducedDensityFirst (n := n) (d := d) m hm ψ (OMA_OQP35_R1_H2.addConfig hdpos u a) u)) = 1 := by
      rw [Finset.sum_eq_single zeroCfg]
      · have hchar0 : ∀ u : Config m d, OMA_OQP35_R1_H2.charM zeroCfg u = 1 := by
          intro u
          simp [OMA_OQP35_R1_H2.charM, OMA_OQP35_R1_H2.char1, zeroCfg]
        have hterm0 : ∀ u : Config m d,
            (OMA_OQP35_R1_H2.charM zeroCfg x)⁻¹ *
              (OMA_OQP35_R1_H2.charM zeroCfg u *
                reducedDensityFirst (n := n) (d := d) m hm ψ (OMA_OQP35_R1_H2.addConfig hdpos u a) u) =
            reducedDensityFirst (n := n) (d := d) m hm ψ u u := by
          intro u
          rw [hchar0 x, hchar0 u, inv_one, one_mul, one_mul, ha0, OMA_OQP35_R1_H2.addConfig_zero]
        rw [Finset.mul_sum]
        simp_rw [hterm0]
        exact OMA_OQP35_R1_H2.trace_reduced_eq_one hm ψ hnorm
      · intro b _ hb0
        have hex : ∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0 := by
          by_contra h
          push Not at h
          apply hb0
          ext i
          exact (h i).2
        have hw := hWeyl a b hex
        rw [OMA_OQP35_R1_H2.weyl_eq_reduced_sum hd hm ψ a b] at hw
        rw [hw, mul_zero]
      · intro hnot; exact (hnot (Finset.mem_univ zeroCfg)).elim
    rw [hlhs] at hinv_sum
    apply mul_left_cancel₀ hdm_ne
    rw [← hinv_sum, mul_inv_cancel₀ hdm_ne]
  · simp only [hxy, ↓reduceIte]
    have ha_nz : ∃ i : Fin m, (a i).1 ≠ 0 := by
      by_contra h
      push Not at h
      have ha0 : a = zeroCfg := by ext i; exact h i
      have hxeqy : x = y := by
        have h1 := OMA_OQP35_R1_H2.addConfig_subConfig hdpos x y
        change OMA_OQP35_R1_H2.addConfig hdpos y a = x at h1
        rw [ha0, OMA_OQP35_R1_H2.addConfig_zero] at h1
        exact h1.symm
      exact hxy hxeqy
    have hlhs :
        (∑ b : Config m d,
          (OMA_OQP35_R1_H2.charM b y)⁻¹ *
            (∑ u : Config m d,
              OMA_OQP35_R1_H2.charM b u *
                reducedDensityFirst (n := n) (d := d) m hm ψ (OMA_OQP35_R1_H2.addConfig hdpos u a) u)) = 0 := by
      refine Finset.sum_eq_zero fun b _ => ?_
      obtain ⟨i, hi⟩ := ha_nz
      have hw := hWeyl a b ⟨i, Or.inl hi⟩
      rw [OMA_OQP35_R1_H2.weyl_eq_reduced_sum hd hm ψ a b] at hw
      rw [hw, mul_zero]
    rw [hlhs] at hinv_sum
    exact (mul_eq_zero.mp hinv_sum.symm).resolve_left hdm_ne
