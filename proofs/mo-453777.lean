import OMAStatements.S_mo_453777
import Mathlib

namespace OMA.S_mo_453777

/-- The product ring `ℤ^ℕ`, as a type synonym so that `ℕ → RR` carries the plain
`RR`-module structure. -/
def RR : Type := ℕ → ℤ

instance : CommRing RR := inferInstanceAs (CommRing (ℕ → ℤ))

lemma RR_mul_apply (a b : RR) (n : ℕ) : (a * b) n = a n * b n := rfl
lemma RR_add_apply (a b : RR) (n : ℕ) : (a + b) n = a n + b n := rfl
lemma RR_zero_apply (n : ℕ) : (0 : RR) n = 0 := rfl
lemma RR_one_apply (n : ℕ) : (1 : RR) n = 1 := rfl
lemma RR_intCast_apply (c : ℤ) (n : ℕ) : (c : RR) n = c := rfl
lemma RR_pow_apply (a : RR) (k : ℕ) (n : ℕ) : (a ^ k) n = (a n) ^ k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [pow_succ, RR_mul_apply, ih, pow_succ]
lemma RR_ext (a b : RR) (h : ∀ n, a n = b n) : a = b := funext h

lemma int_zero_of_dvd_pow (c : ℤ) (hc : 2 ≤ c) (z : ℤ) (h : ∀ k : ℕ, c ^ k ∣ z) : z = 0 := by
  by_contra hz
  have hlt : z.natAbs < (c ^ z.natAbs).natAbs := by
    rw [Int.natAbs_pow]
    have hc' : 2 ≤ c.natAbs := by omega
    calc z.natAbs < 2 ^ z.natAbs := Nat.lt_two_pow_self
      _ ≤ c.natAbs ^ z.natAbs := Nat.pow_le_pow_left hc' _
  exact hz (Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (h z.natAbs) hlt)

lemma rr_zero_of_dvd_pow (c : ℤ) (hc : 2 ≤ c) (r : RR)
    (h : ∀ k : ℕ, ∃ s : RR, r = (c : RR) ^ k * s) : r = 0 := by
  apply RR_ext
  intro n
  rw [RR_zero_apply]
  apply int_zero_of_dvd_pow c hc
  intro k
  obtain ⟨s, hs⟩ := h k
  refine ⟨s n, ?_⟩
  rw [hs, RR_mul_apply, RR_pow_apply, RR_intCast_apply]

lemma single_eq_smul {R : Type} [CommRing R] (i : ℕ) (a : R) :
    (Pi.single i a : ℕ → R) = a • (Pi.single i (1 : R) : ℕ → R) := by
  funext j
  by_cases h : j = i
  · subst h; simp
  · simp [Pi.single_apply, h]

lemma mu_tail {R : Type} [CommRing R] (μ : (ℕ → R) →ₗ[R] R)
    (hμ : ∀ i : ℕ, μ (Pi.single i 1) = 0) (c : ℤ) (w : ℕ → R) (k : ℕ) :
    ∃ s : R, μ (fun i => (c : R) ^ i * w i) = (c : R) ^ k * s := by
  set f : ℕ → R := fun i => (c : R) ^ i * w i with hf
  set h' : ℕ → R := fun i => if i < k then 0 else (c : R) ^ (i - k) * w i with hh'
  have hsplit : f = (∑ i ∈ Finset.range k, (Pi.single i (f i) : ℕ → R)) + ((c : R) ^ k) • h' := by
    funext j
    simp only [Pi.add_apply, Finset.sum_apply, Finset.sum_pi_single, Finset.mem_range,
      Pi.smul_apply, smul_eq_mul, hh', hf]
    by_cases hj : j < k
    · simp [hj]
    · simp only [hj, if_false, zero_add]
      rw [← mul_assoc, ← pow_add]
      congr 2
      omega
  refine ⟨μ h', ?_⟩
  change μ f = _
  rw [hsplit, map_add, map_sum, map_smul, smul_eq_mul]
  have h0 : ∑ i ∈ Finset.range k, μ (Pi.single i (f i)) = 0 := by
    apply Finset.sum_eq_zero
    intro i _
    rw [single_eq_smul, map_smul, hμ, smul_zero]
  rw [h0, zero_add]

lemma presp_gen {R : Type} [CommRing R]
    (h2 : ∀ r : R, (∀ k : ℕ, ∃ s : R, r = ((2 : ℤ) : R) ^ k * s) → r = 0)
    (h3 : ∀ r : R, (∀ k : ℕ, ∃ s : R, r = ((3 : ℤ) : R) ^ k * s) → r = 0) :
    Prespeckerian R := by
  intro μ hμ
  refine LinearMap.ext (fun v => ?_)
  have hcop : ∀ i : ℕ, IsCoprime ((2 : ℤ) ^ i) ((3 : ℤ) ^ i) := by
    intro i
    have : IsCoprime (2 : ℤ) 3 := by
      rw [Int.isCoprime_iff_gcd_eq_one]; rfl
    exact this.pow
  choose u w huw using hcop
  have hdec : v = (fun i => ((2 : ℤ) : R) ^ i * (((u i : ℤ) : R) * v i)) +
      (fun i => ((3 : ℤ) : R) ^ i * (((w i : ℤ) : R) * v i)) := by
    funext i
    have e := huw i
    have e' : ((u i : ℤ) : R) * ((2 : ℤ) : R) ^ i + ((w i : ℤ) : R) * ((3 : ℤ) : R) ^ i = 1 := by
      have := congrArg (fun z : ℤ => (z : R)) e
      simpa using this
    simp only [Pi.add_apply]
    calc v i = 1 * v i := by ring
      _ = _ := by rw [← e']; ring
  rw [hdec, map_add]
  rw [h2 _ (fun k => mu_tail μ hμ 2 _ k), h3 _ (fun k => mu_tail μ hμ 3 _ k)]
  simp

lemma presp : Prespeckerian RR :=
  presp_gen (rr_zero_of_dvd_pow 2 (by norm_num)) (rr_zero_of_dvd_pow 3 (by norm_num))

def diag : (ℕ → RR) →ₗ[RR] RR where
  toFun v := ((fun n => v n n : ℕ → ℤ) : RR)
  map_add' v v' := rfl
  map_smul' r v := rfl

lemma not_sp : ¬ Speckerian RR := by
  intro h
  obtain ⟨x, hx⟩ := h diag
  obtain ⟨n, hn⟩ := x.support.exists_nat_subset_range
  have hnot : n ∉ x.support := fun h => by
    have := Finset.mem_range.mp (hn h); omega
  have hsum : x.sum (fun i a => (Pi.single n (1 : RR) : ℕ → RR) i * a) = 0 := by
    unfold Finsupp.sum
    apply Finset.sum_eq_zero
    intro i hi
    have hin : i ≠ n := fun h => hnot (h ▸ hi)
    dsimp only
    rw [Pi.single_eq_of_ne hin, zero_mul]
  have h1 := hx (Pi.single n 1)
  rw [hsum] at h1
  have h2 : (diag (Pi.single n 1)) n = (0 : RR) n := by rw [h1]
  have h3 : (diag (Pi.single n 1)) n = 1 := by
    show (Pi.single n (1 : RR) : ℕ → RR) n n = 1
    rw [Pi.single_eq_same]; rfl
  rw [h3, RR_zero_apply] at h2
  exact one_ne_zero h2

end OMA.S_mo_453777

theorem OMA.solution : type_of% @OMA.S_mo_453777.main :=
  ⟨OMA.S_mo_453777.RR, inferInstance, OMA.S_mo_453777.presp, OMA.S_mo_453777.not_sp⟩
