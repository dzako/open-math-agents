import OMAStatements.S_oeis_a324252
import Mathlib

namespace A324252P

theorem y_zero_of_sq {x y : ℤ} (h : x ^ 2 = 2 * y ^ 2) : y = 0 := by
  by_contra hy
  have hx : x ≠ 0 := by
    rintro rfl
    apply hy
    have : y ^ 2 = 0 := by linarith
    exact pow_eq_zero_iff two_ne_zero |>.mp this
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have h1 : padicValInt 2 (x ^ 2) = padicValInt 2 (2 * y ^ 2) := by rw [h]
  rw [sq, sq, padicValInt.mul hx hx, padicValInt.mul two_ne_zero (mul_ne_zero hy hy),
    padicValInt.mul hy hy] at h1
  have h2 : padicValInt 2 2 = 1 := padicValInt.self (by norm_num)
  omega

theorem fwd (k : ℕ) (x y : ℤ) (hg : Int.gcd x y = 1) (hk : x ^ 2 - 2 * y ^ 2 = (k : ℤ)) :
    IsSquare (2 : ZMod k) := by
  obtain ⟨u, v, huv⟩ := Int.isCoprime_iff_gcd_eq_one.mpr hg
  have hA : (2 * u ^ 2 * y + 2 * u * v * x + v ^ 2 * y) * y + u ^ 2 * (k : ℤ) = 1 := by
    rw [← hk]; linear_combination (u * x + v * y + 1) * huv
  set A : ℤ := 2 * u ^ 2 * y + 2 * u * v * x + v ^ 2 * y
  have e1 : (A : ZMod k) * (y : ZMod k) = 1 := by
    have := congrArg (fun z : ℤ => (z : ZMod k)) hA
    push_cast at this
    simpa using this
  have e2 : (x : ZMod k) ^ 2 - 2 * (y : ZMod k) ^ 2 = 0 := by
    have := congrArg (fun z : ℤ => (z : ZMod k)) hk
    push_cast at this
    rw [this]; simp
  refine ⟨(x : ZMod k) * (A : ZMod k), ?_⟩
  linear_combination (-2 * (1 + (A : ZMod k) * y)) * e1 - (A : ZMod k) ^ 2 * e2

theorem gcd_one (k c x y t : ℤ) (hk : k ≠ 0) (ht : t = 1 ∨ t = -1) (hc : k ∣ c ^ 2 - 2)
    (hxy : k ∣ x - c * y) (he : x ^ 2 - 2 * y ^ 2 = k * t) : IsCoprime x y := by
  rw [Int.isCoprime_iff_gcd_eq_one]
  obtain ⟨a, ha⟩ : (Int.gcd x y : ℤ) ∣ x := Int.gcd_dvd_left x y
  obtain ⟨b, hb⟩ : (Int.gcd x y : ℤ) ∣ y := Int.gcd_dvd_right x y
  obtain ⟨m, hm⟩ := hxy
  obtain ⟨n, hn⟩ := hc
  have key : k * t = k * ((Int.gcd x y : ℤ) * (m * (a + c * b) + (Int.gcd x y : ℤ) * n * b ^ 2)) := by
    generalize (Int.gcd x y : ℤ) = G at ha hb ⊢
    subst ha hb
    linear_combination (-1) * he + G * (a + c * b) * hm + G ^ 2 * b ^ 2 * hn
  have ht' := mul_left_cancel₀ hk key
  have hd : (Int.gcd x y : ℤ) ∣ 1 := by
    rcases ht with h | h
    · rw [← h, ht']; exact dvd_mul_right _ _
    · rw [← neg_neg (1 : ℤ), ← h, ht']; exact (dvd_mul_right _ _).neg_right
  have := Int.eq_one_of_dvd_one (by positivity) hd
  exact_mod_cast this

theorem bwd (k : ℕ) (hk : 0 < k) (h : IsSquare (2 : ZMod k)) :
    ∃ x y : ℤ, Int.gcd x y = 1 ∧ x ^ 2 - 2 * y ^ 2 = (k : ℤ) := by
  rcases Nat.lt_or_ge k 2 with hk1 | hk2
  · have : k = 1 := by omega
    subst this; exact ⟨1, 0, by decide, by norm_num⟩
  obtain ⟨r, hr⟩ := h
  have : NeZero k := ⟨by omega⟩
  set c : ℤ := (r.val : ℤ) with hcdef
  have hcr : (c : ZMod k) = r := by simp [c]
  have hc2 : (k : ℤ) ∣ c ^ 2 - 2 := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    push_cast; rw [hcr, sq, ← hr]; ring
  set s := Nat.sqrt k with hsdef
  have hs : s * s ≤ k := Nat.sqrt_le k
  have hs' : k < (s + 1) * (s + 1) := Nat.lt_succ_sqrt k
  let S : Finset (ℕ × ℕ) := Finset.range (s + 1) ×ˢ Finset.range (s + 1)
  let f : ℕ × ℕ → ZMod k := fun p => (((p.1 : ℤ) - c * (p.2 : ℤ) : ℤ) : ZMod k)
  have hcard : (Finset.univ : Finset (ZMod k)).card < S.card := by
    rw [Finset.card_univ, ZMod.card, Finset.card_product, Finset.card_range]; exact hs'
  obtain ⟨p, hp, q, hq, hpq, hfpq⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hcard (f := f) (fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _))
  simp only [S, Finset.mem_product, Finset.mem_range] at hp hq
  have hxy : (k : ℤ) ∣ ((p.1 : ℤ) - q.1) - c * ((p.2 : ℤ) - q.2) := by
    rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
    have : f p = f q := hfpq
    simp only [f] at this; push_cast at this ⊢
    linear_combination this
  generalize hx : (p.1 : ℤ) - q.1 = x at hxy
  generalize hy : (p.2 : ℤ) - q.2 = y at hxy
  have hsk : ((s : ℤ)) * s ≤ k := by exact_mod_cast hs
  have hxb : x * x ≤ k := by
    have h1 : x ≤ s := by omega
    have h2 : -(s : ℤ) ≤ x := by omega
    nlinarith
  have hyb : y * y ≤ k := by
    have h1 : y ≤ s := by omega
    have h2 : -(s : ℤ) ≤ y := by omega
    nlinarith
  have hnz : ¬ (x = 0 ∧ y = 0) := by
    rintro ⟨rfl, rfl⟩
    apply hpq
    exact Prod.ext (by omega) (by omega)
  have hdiv : (k : ℤ) ∣ x ^ 2 - 2 * y ^ 2 := by
    have : x ^ 2 - 2 * y ^ 2 = (x - c * y) * (x + c * y) + (c ^ 2 - 2) * y ^ 2 := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_left hxy _) (dvd_mul_of_dvd_left hc2 _)
  obtain ⟨t, ht⟩ := hdiv
  have hkpos : (0 : ℤ) < k := by exact_mod_cast hk
  have ex : x ^ 2 = x * x := sq x
  have ey : y ^ 2 = y * y := sq y
  have hup : (k : ℤ) * t ≤ k * 1 := by
    rw [← ht]; nlinarith [mul_self_nonneg y]
  have ht1 : t ≤ 1 := le_of_mul_le_mul_left hup hkpos
  have hlow : (k : ℤ) * (-2) ≤ k * t := by
    rw [← ht]; nlinarith [mul_self_nonneg x]
  have ht2 : -2 ≤ t := le_of_mul_le_mul_left hlow hkpos
  have hk0 : (k : ℤ) ≠ 0 := by omega
  interval_cases t
  · -- t = -2: x = 0, y^2 = k
    exfalso
    have hxx : x * x ≤ 0 := by linarith
    have hx0 : x = 0 := by
      have := mul_self_nonneg x
      exact mul_self_eq_zero.mp (le_antisymm hxx this)
    subst hx0
    have hyk : y * y = k := by linarith
    have hy0 : y ≠ 0 := by
      rintro rfl; simp at hyk; omega
    have h1 : y * y ∣ c * y := by rw [hyk]; simpa using hxy
    have h2 : y ∣ c := (mul_dvd_mul_iff_right hy0).mp h1
    have h3 : y * y ∣ c ^ 2 := by rw [sq]; exact mul_dvd_mul h2 h2
    have h4 : y * y ∣ 2 := by
      have : y * y ∣ c ^ 2 - (c ^ 2 - 2) := dvd_sub h3 (hyk ▸ hc2)
      simpa using this
    have h5 := Int.le_of_dvd (by norm_num) h4
    have : (k : ℤ) ≥ 2 := by exact_mod_cast hk2
    have h6 : y ^ 2 = 2 * 1 ^ 2 := by linarith
    have := y_zero_of_sq h6
    norm_num at this
  · -- t = -1
    have hcop := gcd_one k c x y (-1) hk0 (Or.inr rfl) hc2 hxy ht
    obtain ⟨u, v, huv⟩ := hcop
    refine ⟨x + 2 * y, x + y, ?_, ?_⟩
    · rw [← Int.isCoprime_iff_gcd_eq_one]
      exact ⟨v - u, 2 * u - v, by linear_combination huv⟩
    · linear_combination (-1) * ht
  · -- t = 0
    exfalso
    have hy0 : y = 0 := y_zero_of_sq (x := x) (by linarith)
    subst hy0
    have hxx : x * x = 0 := by linarith
    exact hnz ⟨mul_self_eq_zero.mp hxx, rfl⟩
  · -- t = 1
    have hcop := gcd_one k c x y 1 hk0 (Or.inl rfl) hc2 hxy ht
    exact ⟨x, y, Int.isCoprime_iff_gcd_eq_one.mp hcop, by linarith⟩

end A324252P

theorem OMA.solution : type_of% @OMA.S_oeis_a324252.main := by
  intro k hk
  exact ⟨fun ⟨x, y, hg, he⟩ => A324252P.fwd k x y hg he, A324252P.bwd k hk⟩
