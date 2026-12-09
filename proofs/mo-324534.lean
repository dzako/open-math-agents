import OMAStatements.S_mo_324534
import Mathlib

namespace MO324534

def h (r : ℕ) : ℤ := if r = 0 then 1 else if r = 1 then -1 else 0

theorem block (d : ℕ) (hd : 2 ≤ d) : ∀ c : ℕ, ∑ t ∈ Finset.range d, h ((c + t) % d) = 0 := by
  intro c
  induction c with
  | zero =>
    obtain ⟨e, rfl⟩ : ∃ e, d = e + 2 := ⟨d - 2, by omega⟩
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    have : ∀ i ∈ Finset.range e, h ((0 + (i + 1 + 1)) % (e + 2)) = 0 := by
      intro i hi
      rw [Finset.mem_range] at hi
      rw [Nat.mod_eq_of_lt (by omega)]
      simp [h]
    rw [Finset.sum_eq_zero this]
    simp [h, Nat.mod_eq_of_lt (by omega : 1 < e + 2)]
  | succ c ih =>
    have e1 := Finset.sum_range_succ (fun t => h ((c + t) % d)) d
    have e2 := Finset.sum_range_succ' (fun t => h ((c + t) % d)) d
    have : (c + d) % d = (c + 0) % d := by simp
    have e3 : ∑ t ∈ Finset.range d, h ((c + 1 + t) % d) = ∑ t ∈ Finset.range d, h ((c + (t + 1)) % d) := by
      apply Finset.sum_congr rfl; intro t _; congr 2; ring
    rw [e3]
    rw [this] at e1
    linarith

theorem blocks (d : ℕ) (hd : 2 ≤ d) (c : ℕ) : ∀ q : ℕ, ∑ t ∈ Finset.range (d * q), h ((c + t) % d) = 0 := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    rw [Nat.mul_succ, Finset.sum_range_add, ih, zero_add]
    have := block d hd (c + d * q)
    rw [← this]
    apply Finset.sum_congr rfl; intro t _
    congr 2; ring

end MO324534

open MO324534 in
theorem OMA.solution : type_of% @OMA.S_mo_324534.main := by
  intro n w hw hwn hg
  set d := Nat.gcd n w with hd
  have hdn : d ∣ n := Nat.gcd_dvd_left n w
  have hdw : d ∣ w := Nat.gcd_dvd_right n w
  have hd2 : 2 ≤ d := hg
  have hn : 0 < n := by omega
  rw [← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun j : Fin n => h (j.val % d), ?_, ?_⟩
  · intro h0
    have := congrFun h0 ⟨0, hn⟩
    simp [h] at this
  · funext i
    simp only [Matrix.mulVec, dotProduct, OMA.S_mo_324534.cyclicBand, Matrix.of_apply, Pi.zero_apply]
    let g : ℕ → Fin n := fun t => ⟨(i.val + t) % n, Nat.mod_lt _ hn⟩
    have hinj : Set.InjOn g (Finset.range w : Set ℕ) := by
      intro a ha b hb hab
      simp only [Finset.coe_range, Set.mem_Iio] at ha hb
      have := congrArg Fin.val hab
      simp only [g] at this
      have hmod := Nat.ModEq.add_left_cancel' i.val this
      rcases le_total a b with hab' | hab'
      · have := (Nat.modEq_iff_dvd' hab').mp hmod
        obtain ⟨k, hk⟩ := this
        rcases k with _ | k
        · omega
        · have := Nat.le_mul_of_pos_right n (by omega : 0 < k + 1); omega
      · have := (Nat.modEq_iff_dvd' hab').mp hmod.symm
        obtain ⟨k, hk⟩ := this
        rcases k with _ | k
        · omega
        · have := Nat.le_mul_of_pos_right n (by omega : 0 < k + 1); omega
    have hrw : ∀ j : Fin n, ((if ∃ t < w, (i.val + t) % n = j.val then (1 : ℤ) else 0) * h (j.val % d)) =
        if j ∈ (Finset.range w).image g then h (j.val % d) else 0 := by
      intro j
      have : (∃ t < w, (i.val + t) % n = j.val) ↔ j ∈ (Finset.range w).image g := by
        simp only [Finset.mem_image, Finset.mem_range, g]
        constructor
        · rintro ⟨t, ht, he⟩; exact ⟨t, ht, Fin.ext he⟩
        · rintro ⟨t, ht, he⟩; exact ⟨t, ht, congrArg Fin.val he⟩
      by_cases hj : j ∈ (Finset.range w).image g
      · rw [if_pos (this.mpr hj), if_pos hj, one_mul]
      · rw [if_neg (fun hh => hj (this.mp hh)), if_neg hj, zero_mul]
    rw [Finset.sum_congr rfl (fun j _ => hrw j), Finset.sum_ite_mem, Finset.univ_inter,
      Finset.sum_image hinj]
    simp only [g]
    have : ∀ t ∈ Finset.range w, h ((i.val + t) % n % d) = h ((i.val + t) % d) := by
      intro t _; rw [Nat.mod_mod_of_dvd _ hdn]
    rw [Finset.sum_congr rfl this]
    obtain ⟨q, hq⟩ := hdw
    rw [hq]
    exact blocks d hd2 i.val q
