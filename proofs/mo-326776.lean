import OMAStatements.S_mo_326776
import Mathlib

open scoped BigOperators Matrix

namespace OMA.P_mo_326776

open OMA.S_mo_326776

theorem row_le {n r : ℕ} (B : Fin r → Fin n → ℤ) (i : Fin r) :
    (∑ j, |B i j|) ≤ (entrySum B : ℤ) := by
  unfold entrySum
  push_cast
  exact Finset.single_le_sum (f := fun i => ∑ j, |B i j|)
    (fun i _ => Finset.sum_nonneg fun j _ => abs_nonneg _) (Finset.mem_univ i)

theorem bound_val {n r : ℕ} (B : Fin r → Fin n → ℤ) (H : ℕ) (x : Fin n → ℕ)
    (hx : ∀ j, x j ≤ H) (i : Fin r) :
    |∑ j, B i j * (x j : ℤ)| ≤ (H : ℤ) * entrySum B := by
  calc |∑ j, B i j * (x j : ℤ)| ≤ ∑ j, |B i j * (x j : ℤ)| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ j, |B i j| * (H : ℤ) := by
        refine Finset.sum_le_sum fun j _ => ?_
        rw [abs_mul]
        have : |(x j : ℤ)| ≤ H := by
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast hx j
        exact mul_le_mul_of_nonneg_left this (abs_nonneg _)
    _ = (H : ℤ) * ∑ j, |B i j| := by
        rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ => mul_comm _ _
    _ ≤ (H : ℤ) * entrySum B := mul_le_mul_of_nonneg_left (row_le B i) (by positivity)

theorem card_lt (n r S : ℕ) (hrn : r < n) :
    (2 * ((2 * S + 1) ^ r * S) + 1) ^ r < ((2 * S + 1) ^ r + 1) ^ n := by
  set H := (2 * S + 1) ^ r with hH
  have h1 : 2 * (H * S) + 1 ≤ (2 * S + 1) * (H + 1) := by nlinarith
  calc (2 * (H * S) + 1) ^ r ≤ ((2 * S + 1) * (H + 1)) ^ r := Nat.pow_le_pow_left h1 r
    _ = H * (H + 1) ^ r := by rw [mul_pow, hH]
    _ < (H + 1) * (H + 1) ^ r := by
        have : 0 < (H + 1) ^ r := by positivity
        nlinarith
    _ = (H + 1) ^ (r + 1) := by ring
    _ ≤ (H + 1) ^ n := Nat.pow_le_pow_right (by omega) hrn

theorem part1 : ∀ (n r : ℕ), r < n → ∀ (L : Submodule ℤ (Fin n → ℤ)),
      orthogonal (orthogonal L) = L →
      ∀ (B : Fin r → Fin n → ℤ),
        Submodule.span ℤ (Set.range B) = orthogonal L →
        ∃ v ∈ L, v ≠ 0 ∧
          squaredLength v ≤ (n : ℤ) * ((2 * (entrySum B : ℤ) + 1) ^ r)^2 := by
  intro n r hrn L hLL B hB
  set S := entrySum B with hS
  set H : ℕ := (2 * S + 1) ^ r with hH
  let D : Finset (Fin n → ℕ) := Fintype.piFinset fun _ => Finset.range (H + 1)
  let T : Finset (Fin r → ℤ) :=
    Fintype.piFinset fun _ => Finset.Icc (-((H : ℤ) * S)) ((H : ℤ) * S)
  let φ : (Fin n → ℕ) → (Fin r → ℤ) := fun x i => ∑ j, B i j * (x j : ℤ)
  have hD : ∀ x ∈ D, ∀ j, x j ≤ H := by
    intro x hx j
    have := (Fintype.mem_piFinset.1 hx) j
    rw [Finset.mem_range] at this
    omega
  have hmaps : Set.MapsTo φ D T := by
    intro x hx
    simp only [Finset.mem_coe] at hx ⊢
    rw [Fintype.mem_piFinset]
    intro i
    rw [Finset.mem_Icc]
    have := bound_val B H x (hD x hx) i
    rw [abs_le] at this
    exact this
  have hcard : T.card < D.card := by
    simp only [T, D, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ,
      Fintype.card_fin, Finset.card_range, Int.card_Icc]
    have : ((H : ℤ) * S + 1 - -((H : ℤ) * S)).toNat = 2 * (H * S) + 1 := by
      have : ((H : ℤ) * S + 1 - -((H : ℤ) * S)) = ((2 * (H * S) + 1 : ℕ) : ℤ) := by
        push_cast; ring
      rw [this, Int.toNat_natCast]
    rw [this]
    exact card_lt n r S hrn
  obtain ⟨x, hx, y, hy, hxy, hφ⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard hmaps
  refine ⟨fun j => (x j : ℤ) - y j, ?_, ?_, ?_⟩
  · rw [← hLL]
    show ∀ w ∈ orthogonal L, w ⬝ᵥ (fun j => (x j : ℤ) - y j) = 0
    intro w hw
    rw [← hB] at hw
    induction hw using Submodule.span_induction with
    | mem w hw =>
      obtain ⟨i, rfl⟩ := hw
      have := congrFun hφ i
      simp only [φ] at this
      simp only [dotProduct, mul_sub, Finset.sum_sub_distrib, this, sub_self]
    | zero => exact zero_dotProduct _
    | add a b _ _ ha hb => rw [add_dotProduct, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_dotProduct, ha, smul_zero]
  · intro h0
    apply hxy
    funext j
    have := congrFun h0 j
    simp only [Pi.zero_apply, sub_eq_zero] at this
    exact_mod_cast this
  · unfold squaredLength
    have hb : ∀ j, ((x j : ℤ) - y j) ^ 2 ≤ (H : ℤ) ^ 2 := by
      intro j
      have h1 : (x j : ℤ) ≤ H := by exact_mod_cast hD x hx j
      have h2 : (y j : ℤ) ≤ H := by exact_mod_cast hD y hy j
      have h3 : (0 : ℤ) ≤ x j := by positivity
      have h4 : (0 : ℤ) ≤ y j := by positivity
      nlinarith
    calc (∑ j, ((x j : ℤ) - y j) ^ 2) ≤ ∑ _j : Fin n, (H : ℤ) ^ 2 :=
          Finset.sum_le_sum fun j _ => hb j
      _ = (n : ℤ) * ((2 * (S : ℤ) + 1) ^ r) ^ 2 := by
          simp [hH]

theorem orth_span (a v : Fin 2 → ℤ) :
    (∀ w ∈ Submodule.span ℤ ({a} : Set (Fin 2 → ℤ)), w ⬝ᵥ v = 0) ↔ a ⬝ᵥ v = 0 := by
  constructor
  · intro h
    exact h a (Submodule.subset_span rfl)
  · intro h w hw
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hw
    rw [smul_dotProduct, h, smul_zero]

theorem part2 : ∀ C : ℕ, ∃ L : Submodule ℤ (Fin 2 → ℤ),
      orthogonal L = orthogonal horizontalAxis ∧ L ≠ ⊥ ∧
      ∀ v ∈ L, v ≠ 0 → (C : ℤ)^2 < squaredLength v := by
  intro C
  refine ⟨Submodule.span ℤ {![(C : ℤ) + 1, 0]}, ?_, ?_, ?_⟩
  · ext v
    show (∀ w ∈ Submodule.span ℤ ({![(C : ℤ) + 1, 0]} : Set (Fin 2 → ℤ)), w ⬝ᵥ v = 0) ↔
      (∀ w ∈ Submodule.span ℤ ({![1, 0]} : Set (Fin 2 → ℤ)), w ⬝ᵥ v = 0)
    rw [orth_span, orth_span]
    simp only [dotProduct, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, zero_mul, add_zero, one_mul]
    constructor
    · intro h
      rcases mul_eq_zero.1 h with h | h
      · omega
      · exact h
    · intro h
      rw [h, mul_zero]
  · rw [Submodule.ne_bot_iff]
    refine ⟨![(C : ℤ) + 1, 0], Submodule.subset_span rfl, ?_⟩
    intro h
    have := congrFun h 0
    simp at this
    omega
  · intro v hv hv0
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hv
    have hc : c ≠ 0 := by
      rintro rfl
      exact hv0 (zero_smul _ _)
    unfold squaredLength
    simp only [Fin.sum_univ_two, Pi.smul_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.head_cons, smul_eq_mul, mul_zero]
    have hc2 : 1 ≤ c ^ 2 := by
      rcases lt_or_gt_of_ne hc with h | h <;> nlinarith
    have hC : (0 : ℤ) ≤ C := by positivity
    nlinarith

end OMA.P_mo_326776

theorem OMA.solution : type_of% @OMA.S_mo_326776.main :=
  ⟨OMA.P_mo_326776.part1, OMA.P_mo_326776.part2⟩
