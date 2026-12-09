import OMAReductions.R_OpenQuantumProblem35_ame_11_6_open_R1

-- Step OpenQuantumProblem35.ame_11_6_open.R1.H2: hypothesis H2 of reduction OpenQuantumProblem35.ame_11_6_open.R1
-- Credit: @GearoidDC
-- Adapted from @7fff-zip's Fourier inversion proof, PR #137976 (Apache-2.0),
-- proofs/OpenQuantumProblem35.ame_8_4_open.R1.H2.lean, commit 2dd24fd39370debb912adb9efce1208c0c6b56a2.
-- Retain the general inversion lemmas. Replace the normalized conclusion by a
-- scalar identity for arbitrary vectors, then specialize for @webtrading111's R1.

/-!
Fourier lemmas from OpenQuantumProblem35.ame_8_4_open.R1: Fourier inversion for the qudit
Heisenberg-Weyl operators. With rho the reduced density matrix on the first m parties, the
expectation of X^a Z^b equals the sum over u of omega^(b.u) rho(u+a, u); vanishing for all
nontrivial (a, b), together with normalization, forces rho = d^(-m) I by orthogonality of the
characters of (Z/d)^m.
-/

open OpenQuantumProblem35
open scoped BigOperators

namespace OQP35H2

theorem exp_eq_pow (d k : ℕ) :
    Complex.exp (2 * Real.pi * Complex.I * ((k : ℕ) : ℂ) / (d : ℂ)) =
      Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) ^ k := by
  rw [← Complex.exp_nat_mul]
  congr 1
  ring

theorem sum_root_pow (d t : ℕ) (hd : 0 < d) :
    (∑ c : Fin d, Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) ^ (c.1 * t)) =
      if d ∣ t then (d : ℂ) else 0 := by
  have hprim := Complex.isPrimitiveRoot_exp d (by omega)
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) with hζ
  have h1 : (∑ c : Fin d, ζ ^ (c.1 * t)) = ∑ c ∈ Finset.range d, (ζ ^ t) ^ c := by
    rw [Fin.sum_univ_eq_sum_range (fun c => ζ ^ (c * t)) d]
    refine Finset.sum_congr rfl ?_
    intro c _
    rw [← pow_mul, mul_comm]
  rw [h1]
  split_ifs with hdt
  · have : ζ ^ t = 1 := (hprim.pow_eq_one_iff_dvd t).2 hdt
    simp [this]
  · have hne : ζ ^ t ≠ 1 := fun h => hdt ((hprim.pow_eq_one_iff_dvd t).1 h)
    rw [geom_sum_eq hne]
    have : (ζ ^ t) ^ d = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, hprim.pow_eq_one, one_pow]
    simp [this]

theorem dvd_iff_eq (d u v : ℕ) (hu : u < d) (hv : v < d) :
    d ∣ u + (d - v) ↔ u = v := by
  constructor
  · intro h
    rcases le_or_gt v u with huv | huv
    · have e : u + (d - v) = (u - v) + d := by omega
      rw [e, Nat.dvd_add_self_right] at h
      have := Nat.eq_zero_of_dvd_of_lt h (by omega)
      omega
    · have hpos : 0 < u + (d - v) := by omega
      have := Nat.le_of_dvd hpos h
      omega
  · intro h
    subst h
    have e : u + (d - u) = d := by omega
    rw [e]

theorem mod_eq_zero_iff (d u v : ℕ) (hu : u < d) (hv : v < d) :
    (u + (d - v)) % d = 0 ↔ u = v := by
  rw [← Nat.dvd_iff_mod_eq_zero]
  exact dvd_iff_eq d u v hu hv

theorem add_sub_mod (d u v : ℕ) (hu : u < d) (hv : v < d) :
    (v + (u + (d - v)) % d) % d = u := by
  rw [Nat.add_mod_mod]
  have e : v + (u + (d - v)) = u + d := by omega
  rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hu]

/-- Splitting a configuration into its first `m` and last `n - m` parties. -/
def splitEquiv (n d m : ℕ) (hm : m ≤ n) : Config m d × Config (n - m) d ≃ Config n d where
  toFun p := combineFirst (n := n) (d := d) m hm p.1 p.2
  invFun x := (fun i => x (leftIndex hm i), fun i => x (rightIndex hm i))
  left_inv p := by
    rcases p with ⟨u, z⟩
    simp
  right_inv x := by
    funext j
    unfold combineFirst
    dsimp only
    split_ifs with hj
    · rfl
    · simp only [rightIndex]
      congr 1
      ext
      simp only
      omega


/-- The Weyl expectation `⟨ψ| X^a Z^b |ψ⟩` on the first `m` parties, as in `H2`. -/
noncomputable def S (n d m : ℕ) (hm : m ≤ n) (hd0 : 0 < d) (ψ : StateVector n d)
    (a b : Config m d) : ℂ :=
  ∑ x : Config n d,
    star (ψ x) *
      (∏ i : Fin m,
        Complex.exp (2 * Real.pi * Complex.I *
          (((b i).1 * (x (leftIndex hm i)).1 : ℕ) : ℂ) / (d : ℂ))) *
      ψ (fun j =>
        if hj : j.1 < m then
          ⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd0⟩
        else x j)

/-- Componentwise addition modulo `d`. -/
def addC (d m : ℕ) (hd0 : 0 < d) (u a : Config m d) : Config m d :=
  fun i => ⟨((u i).1 + (a i).1) % d, Nat.mod_lt _ hd0⟩

theorem shift_comb (n d m : ℕ) (hm : m ≤ n) (hd0 : 0 < d) (a u : Config m d)
    (z : Config (n - m) d) :
    (fun j : Fin n =>
        if hj : j.1 < m then
          (⟨((combineFirst (n := n) (d := d) m hm u z j).1 + (a ⟨j.1, hj⟩).1) % d,
            Nat.mod_lt _ hd0⟩ : Fin d)
        else combineFirst (n := n) (d := d) m hm u z j) =
      combineFirst (n := n) (d := d) m hm (addC d m hd0 u a) z := by
  funext j
  by_cases hj : j.1 < m
  · simp [combineFirst, addC, hj]
  · simp [combineFirst, hj]

theorem main_identity (n d m : ℕ) (hm : m ≤ n) (hd0 : 0 < d) (ψ : StateVector n d)
    (a y : Config m d) :
    (∑ b : Config m d,
      (∏ i : Fin m, Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) ^ ((b i).1 * (d - (y i).1))) *
        S n d m hm hd0 ψ a b) =
      (d : ℂ) ^ m * reducedDensityFirst (n := n) (d := d) m hm ψ (addC d m hd0 y a) y := by
  set ζ := Complex.exp (2 * Real.pi * Complex.I / (d : ℂ)) with hζ
  unfold S
  simp only [exp_eq_pow]
  rw [← hζ]
  have step1 : ∀ x : Config n d,
      (∑ b : Config m d, ∏ i : Fin m, ζ ^ ((b i).1 * ((x (leftIndex hm i)).1 + (d - (y i).1)))) =
        if ∀ i : Fin m, (x (leftIndex hm i)).1 = (y i).1 then (d : ℂ) ^ m else 0 := by
    intro x
    rw [show (∑ b : Config m d, ∏ i : Fin m,
        ζ ^ ((b i).1 * ((x (leftIndex hm i)).1 + (d - (y i).1)))) =
        ∏ i : Fin m, ∑ c : Fin d, ζ ^ (c.1 * ((x (leftIndex hm i)).1 + (d - (y i).1))) from
        (Fintype.prod_sum (fun i (c : Fin d) =>
          ζ ^ (c.1 * ((x (leftIndex hm i)).1 + (d - (y i).1))))).symm]
    simp only [hζ, sum_root_pow d _ hd0, dvd_iff_eq d _ _ (x _).2 (y _).2]
    rw [Finset.prod_ite_zero]
    simp
  calc (∑ b : Config m d, (∏ i : Fin m, ζ ^ ((b i).1 * (d - (y i).1))) *
        ∑ x : Config n d, star (ψ x) * (∏ i : Fin m, ζ ^ ((b i).1 * (x (leftIndex hm i)).1)) *
          ψ (fun j => if hj : j.1 < m then
            (⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd0⟩ : Fin d) else x j))
      = ∑ x : Config n d, star (ψ x) *
          ψ (fun j => if hj : j.1 < m then
            (⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd0⟩ : Fin d) else x j) *
          (∑ b : Config m d, ∏ i : Fin m,
            ζ ^ ((b i).1 * ((x (leftIndex hm i)).1 + (d - (y i).1)))) := by
        simp_rw [Finset.mul_sum]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl ?_
        intro x _
        refine Finset.sum_congr rfl ?_
        intro b _
        have : (∏ i : Fin m, ζ ^ ((b i).1 * ((x (leftIndex hm i)).1 + (d - (y i).1)))) =
            (∏ i : Fin m, ζ ^ ((b i).1 * (x (leftIndex hm i)).1)) *
              ∏ i : Fin m, ζ ^ ((b i).1 * (d - (y i).1)) := by
          rw [← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl ?_
          intro i _
          rw [mul_add, pow_add]
        rw [this]
        ring
    _ = ∑ x : Config n d, star (ψ x) *
          ψ (fun j => if hj : j.1 < m then
            (⟨((x j).1 + (a ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd0⟩ : Fin d) else x j) *
          (if ∀ i : Fin m, (x (leftIndex hm i)).1 = (y i).1 then (d : ℂ) ^ m else 0) := by
        refine Finset.sum_congr rfl ?_
        intro x _
        rw [step1 x]
    _ = ∑ u : Config m d, ∑ z : Config (n - m) d,
          star (ψ (combineFirst (n := n) (d := d) m hm u z)) *
          ψ (combineFirst (n := n) (d := d) m hm (addC d m hd0 u a) z) *
          (if ∀ i : Fin m, (u i).1 = (y i).1 then (d : ℂ) ^ m else 0) := by
        rw [← (splitEquiv n d m hm).sum_comp, Fintype.sum_prod_type]
        refine Finset.sum_congr rfl ?_
        intro u _
        refine Finset.sum_congr rfl ?_
        intro z _
        simp only [splitEquiv, Equiv.coe_fn_mk, combineFirst_leftIndex]
        rw [shift_comb]
    _ = ∑ z : Config (n - m) d,
          star (ψ (combineFirst (n := n) (d := d) m hm y z)) *
          ψ (combineFirst (n := n) (d := d) m hm (addC d m hd0 y a) z) * (d : ℂ) ^ m := by
        rw [Finset.sum_eq_single y]
        · simp
        · intro u _ hu
          have hne : ¬ ∀ i : Fin m, (u i).1 = (y i).1 := by
            intro h
            exact hu (funext fun i => Fin.ext (h i))
          simp [hne]
        · intro h
          exact absurd (Finset.mem_univ y) h
    _ = (d : ℂ) ^ m * reducedDensityFirst (n := n) (d := d) m hm ψ (addC d m hd0 y a) y := by
        unfold reducedDensityFirst
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro z _
        ring


theorem norm_sum (n d : ℕ) (ψ : StateVector n d) (hψ : IsNormalized ψ) :
    (∑ x : Config n d, star (ψ x) * ψ x) = 1 := by
  rw [isNormalized_iff_norm_sq_eq_one, EuclideanSpace.norm_sq_eq] at hψ
  have : (∑ x : Config n d, star (ψ x) * ψ x) =
      ((∑ x : Config n d, ‖ψ.ofLp x‖ ^ 2 : ℝ) : ℂ) := by
    push_cast
    refine Finset.sum_congr rfl ?_
    intro x _
    rw [Complex.star_def, Complex.conj_mul']
  rw [this, hψ]
  simp

end OQP35H2

open OQP35H2


open OpenQuantumProblem35

theorem OQP35H2.scaled_entry (n d m : ℕ) (hm : m ≤ n) (hd0 : 0 < d)
    (ψ : StateVector n d)
    (hS : ∀ a b : Config m d, (∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0) →
      S n d m hm hd0 ψ a b = 0) (x y : Config m d) :
    (d : ℂ)^m * reducedDensityFirst (n := n) (d := d) m hm ψ x y =
      if x = y then ∑ w : Config n d, star (ψ w) * ψ w else 0 := by
  let z : Config m d := fun _ => ⟨0, hd0⟩
  let a : Config m d := fun i => ⟨((x i).1 + (d - (y i).1)) % d, Nat.mod_lt _ hd0⟩
  have hxa : addC d m hd0 y a = x := by
    funext i
    exact Fin.ext (add_sub_mod d (x i).1 (y i).1 (x i).2 (y i).2)
  have h := main_identity n d m hm hd0 ψ a y
  rw [hxa, Finset.sum_eq_single_of_mem z (Finset.mem_univ z)] at h
  · rw [← h]
    simp only [z, Nat.zero_mul, pow_zero, Finset.prod_const_one, one_mul]
    split_ifs with e
    · subst y
      have az : a = z := by
        funext i
        apply Fin.ext
        change ((x i).1 + (d - (x i).1)) % d = 0
        rw [Nat.add_sub_of_le (x i).2.le, Nat.mod_self]
      rw [az]
      unfold S
      refine Finset.sum_congr rfl fun w _ => ?_
      have he : (fun j : Fin n => if hj : j.1 < m then
          (⟨((w j).1 + (z ⟨j.1, hj⟩).1) % d, Nat.mod_lt _ hd0⟩ : Fin d) else w j) = w := by
        funext j
        split
        · exact Fin.ext (by simp [z, Nat.mod_eq_of_lt (w j).2])
        · rfl
      rw [he]
      simp [z]
    · apply hS
      by_contra hn
      push Not at hn
      apply e
      rw [← hxa]
      funext i
      exact Fin.ext (by simp [addC, (hn i).1, Nat.mod_eq_of_lt (y i).2])
  · intro b _ hb
    have hn : ∃ i : Fin m, (a i).1 ≠ 0 ∨ (b i).1 ≠ 0 := by
      by_contra h0
      push Not at h0
      exact hb (funext fun i => Fin.ext (h0 i).2)
    rw [hS a b hn, mul_zero]

theorem OMA.solution : OMA.R_OpenQuantumProblem35_ame_11_6_open_R1.H2 := by
  intro n d m hd hm ψ hψ hyp
  have hd0 : 0 < d := by omega
  funext x y
  have h := scaled_entry n d m hm hd0 ψ hyp x y
  rw [norm_sum n d ψ hψ] at h
  have hc : (Fintype.card (Config m d) : ℂ) = (d : ℂ)^m := by simp
  have hn : (d : ℂ)^m ≠ 0 := pow_ne_zero _ (by exact_mod_cast hd0.ne')
  unfold maximallyMixed
  rw [Matrix.smul_apply, Matrix.one_apply, hc, smul_eq_mul]
  apply mul_left_cancel₀ hn
  rw [h, ← mul_assoc, mul_inv_cancel₀ hn, one_mul]
