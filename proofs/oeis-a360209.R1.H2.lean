import OMAReductions.R_oeis_a360209_R1
import Mathlib

open OMA.S_oeis_a360209

namespace A360209Step

/-- The candidate set whose infimum is `next L`. -/
def Cand (L : List ℕ) : Set ℕ :=
  {m : ℕ | 0 < m ∧ m ∉ L ∧ 1 < Nat.gcd m (L.getD 1 0 + L.getD 0 0) ∧
    Nat.gcd m (L.getD 1 0) = 1 ∧ ∃ p : ℕ, p.Prime ∧ p ∣ m + L.getD 0 0 ∧ ¬ p ∣ L.getD 0 0}

/-- The invariant: some prime divides `a(n-2) + a(n-1)` but not `a(n-2)`. -/
def Inv (L : List ℕ) : Prop :=
  ∃ p : ℕ, p.Prime ∧ p ∣ L.getD 1 0 + L.getD 0 0 ∧ ¬ p ∣ L.getD 1 0

lemma cand_nonempty (L : List ℕ) (h : Inv L) : (Cand L).Nonempty := by
  obtain ⟨p, hp, hdiv, hnd⟩ := h
  set x := L.getD 1 0
  set y := L.getD 0 0
  -- choose `e` with `p ^ e` larger than every element of `L`
  set e := L.sum + 1 with he_def
  have he1 : 1 ≤ e := by omega
  have he : L.sum < p ^ e := lt_trans (Nat.lt_succ_self _) (Nat.lt_pow_self hp.one_lt)
  have hnotmem : p ^ e ∉ L := by
    intro hm
    have := List.le_sum_of_mem hm
    omega
  -- a prime factor of `p ^ e + y`
  have hy2 : 2 ≤ p ^ e + y := by
    have : 2 ≤ p ^ e := le_trans hp.two_le (Nat.le_self_pow (by omega) p)
    omega
  obtain ⟨q, hq, hqd⟩ := Nat.exists_prime_and_dvd (show p ^ e + y ≠ 1 by omega)
  refine ⟨p ^ e, pow_pos hp.pos e, hnotmem, ?_, ?_, q, hq, hqd, ?_⟩
  · -- `p` divides both
    have h1 : p ∣ Nat.gcd (p ^ e) (x + y) :=
      Nat.dvd_gcd (dvd_pow_self p (by omega)) hdiv
    have hpos : 0 < Nat.gcd (p ^ e) (x + y) := Nat.gcd_pos_of_pos_left _ (pow_pos hp.pos e)
    exact lt_of_lt_of_le hp.one_lt (Nat.le_of_dvd hpos h1)
  · exact Nat.Coprime.pow_left e ((Nat.Prime.coprime_iff_not_dvd hp).mpr hnd)
  · intro hqy
    have hqd' : q ∣ y + p ^ e := by rwa [add_comm] at hqd
    have hqpe : q ∣ p ^ e := (Nat.dvd_add_right hqy).mp hqd'
    have hqp : q = p := (Nat.prime_dvd_prime_iff_eq hq hp).mp (hq.dvd_of_dvd_pow hqpe)
    rw [hqp] at hqy
    exact hnd ((Nat.dvd_add_left hqy).mp hdiv)

lemma next_mem (L : List ℕ) (h : Inv L) : next L ∈ Cand L := by
  have := Nat.sInf_mem (cand_nonempty L h)
  simpa [next, Cand] using this

lemma inv_terms : ∀ k, Inv (terms k)
  | 0 => ⟨3, by norm_num, by simp [terms], by simp [terms]⟩
  | k + 1 => by
    have hm := next_mem (terms k) (inv_terms k)
    obtain ⟨_, _, _, _, p, hp, hpd, hpn⟩ := hm
    refine ⟨p, hp, ?_, ?_⟩
    · simp only [terms, List.getD_cons_succ, List.getD_cons_zero]
      simpa [add_comm] using hpd
    · simpa [terms] using hpn

end A360209Step

theorem OMA.solution : OMA.R_oeis_a360209_R1.H2 := by
  intro k
  obtain ⟨h0, h1, -⟩ := A360209Step.next_mem (terms k) (A360209Step.inv_terms k)
  exact ⟨h0, h1⟩
