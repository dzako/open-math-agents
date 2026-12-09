import OMAReductions.R_oeis_a353904_R1
import Mathlib.NumberTheory.LSeries.PrimesInAP
import Mathlib.Data.Nat.Digits.Defs

-- Step oeis-a353904.R1.H1
-- Credit: @KOTATOYADA

section A353904Existence

open OMA.S_oeis_a353904

-- Read the units digit first and choose either 1 or 3 at every position.
private theorem avoiding (x : ℕ) :
    ∃ d a : ℕ, a < 10 ^ d ∧ a.Coprime (10 ^ d) ∧
      ∀ y : ℕ, y % 10 ^ d = a → DigitsDiffer x y := by
  induction x using Nat.strong_induction_on with
  | h x ih =>
    by_cases hx : x = 0
    · subst x
      refine ⟨0, 0, by decide, by decide, ?_⟩
      intro y hy
      simp [DigitsDiffer, Nat.digits_zero]
    · have hxpos : 0 < x := Nat.pos_of_ne_zero hx
      obtain ⟨d, a, ha, _, havoid⟩ := ih (x / 10) (Nat.div_lt_self hxpos (by decide))
      let b := if x % 10 = 1 then 3 else 1
      have hbpos : 0 < b := by dsimp [b]; split <;> omega
      have hb10 : b < 10 := by dsimp [b]; split <;> omega
      have hbne : x % 10 ≠ b := by dsimp [b]; split <;> omega
      have hcop : b.Coprime 10 := by dsimp [b]; split <;> decide
      have hbnd : b + 10 * a < 10 ^ (d + 1) := by
        rw [pow_succ']
        omega
      refine ⟨d + 1, b + 10 * a, hbnd, ?_, ?_⟩
      · exact ((Nat.coprime_add_mul_left_left b 10 a).mpr hcop).pow_right _
      · intro y hy
        rw [pow_succ', Nat.mod_mul] at hy
        have hyl : y % 10 < 10 := Nat.mod_lt _ (by decide)
        have hyb : y % 10 = b := by omega
        have hyq : y / 10 % 10 ^ d = a := by omega
        have hy0 : y ≠ 0 := by
          intro h
          rw [h, Nat.zero_mod] at hyb
          omega
        have hh := havoid (y / 10) hyq
        unfold DigitsDiffer at hh ⊢
        rw [Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hx,
          Nat.digits_eq_cons_digits_div (by decide : 1 < 10) hy0]
        intro pair hp
        rcases List.mem_cons.mp hp with rfl | hp
        · simpa only [hyb] using hbne
        · exact hh pair hp

private theorem candidates (f : ℕ → ℕ) (n : ℕ) (hn : 0 < f n) :
    {k : ℕ | IsCandidate f n k}.Nonempty := by
  obtain ⟨d, a, ha, hcop, havoid⟩ := avoiding (f n)
  let M := max (f n + 1) ((Finset.range (n + 1)).sup f)
  obtain ⟨p, hpM, hp, heq⟩ :=
    Nat.forall_exists_prime_gt_and_modEq M (pow_ne_zero d (by decide : 10 ≠ 0)) hcop
  have hfor : ∀ i ≤ n, f i < p := by
    intro i hi
    have hb : f i ≤ (Finset.range (n + 1)).sup f :=
      Finset.le_sup (f := f) (Finset.mem_range.mpr (by omega))
    exact (hb.trans (le_max_right _ _)).trans_lt hpM
  have hnext : f n + 1 < p := (le_max_left _ _).trans_lt hpM
  have hmod : p % 10 ^ d = a := (show p % 10 ^ d = a % 10 ^ d from heq).trans (Nat.mod_eq_of_lt ha)
  refine ⟨p, hp.pos, fun i hi => (hfor i hi).ne, ?_, hnext.ne', havoid p hmod⟩
  exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hn (hfor n le_rfl))).symm

private noncomputable def stages : ℕ → (ℕ → ℕ)
  | 0 => fun _ => 1
  | n + 1 => Function.update (stages n) (n + 1) (sInf {k : ℕ | IsCandidate (stages n) n k})

private noncomputable def seq (n : ℕ) : ℕ := stages n n

private theorem consistent {i n : ℕ} (hi : i ≤ n) : stages n i = seq i := by
  induction n with
  | zero =>
    have : i = 0 := by omega
    subst i
    rfl
  | succ n ih =>
    by_cases h : i = n + 1
    · subst i
      rfl
    · rw [stages, Function.update_of_ne h]
      exact ih (by omega)

private theorem next_eq (n : ℕ) : seq (n + 1) = sInf {k : ℕ | IsCandidate (stages n) n k} := by
  simp only [seq, stages, Function.update_self]

private theorem positive (n : ℕ) : 0 < seq n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [next_eq]
    exact (Nat.sInf_mem (candidates (stages n) n ih)).1

private theorem transfer (n : ℕ) :
    {k : ℕ | IsCandidate (stages n) n k} = {k : ℕ | IsCandidate seq n k} := by
  ext k
  change IsCandidate (stages n) n k ↔ IsCandidate seq n k
  unfold IsCandidate
  rw [consistent (i := n) le_rfl]
  constructor
  · rintro ⟨hk, hf, hcop, hn, hd⟩
    exact ⟨hk, fun i hi => consistent hi ▸ hf i hi, hcop, hn, hd⟩
  · rintro ⟨hk, hf, hcop, hn, hd⟩
    exact ⟨hk, fun i hi => (consistent hi).symm ▸ hf i hi, hcop, hn, hd⟩

theorem OMA.solution : OMA.R_oeis_a353904_R1.H1 := by
  refine ⟨seq, rfl, ?_⟩
  intro n
  rw [next_eq, ← transfer n]
  exact ⟨Nat.sInf_mem (candidates (stages n) n (positive n)), fun _ hk => Nat.sInf_le hk⟩

end A353904Existence
