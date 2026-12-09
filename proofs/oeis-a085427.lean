import OMAStatements.S_oeis_a085427

def sr (m : ℕ) : ℕ → ℕ → ℕ
  | 0, x => x
  | n + 1, x => sr m n (x ^ 2 % m)

theorem ss (m : ℕ) : ∀ n x, (sr m n x : ZMod m) = x ^ 2 ^ n
  | 0, x => by simp [sr]
  | n + 1, x => by rw [sr, ss, ZMod.natCast_mod, Nat.cast_pow, ← pow_mul, pow_succ']

def f (n k : ℕ) := k * 2 ^ n - 1

theorem ky (n k : ℕ) (h0 : 0 < k) (hn : 4 ≤ n) (hp : (f n k).Prime) :
    sr (f n k) n (3 ^ k) % f n k = 3 ^ 2 := by
  have := Fact.mk hp
  have := Nat.pow_le_pow_right two_pos hn
  have := Nat.le_mul_of_pos_left (2 ^ n) h0
  have hf : 9 < f n k ∧ k * 2 ^ n = f n k - 1 + 2 := by unfold f; omega
  have h3 : ((3 : ℕ) : ZMod (f n k)) ≠ 0 := fun e => by
    have := Nat.le_of_dvd three_pos ((ZMod.natCast_eq_zero_iff 3 _).1 e)
    omega
  have e := ss (f n k) n (3 ^ k)
  rw [Nat.cast_pow, ← pow_mul, hf.2, pow_add, ZMod.pow_card_sub_one_eq_one h3, one_mul] at e
  have := congrArg ZMod.val e
  rwa [ZMod.val_natCast, ← Nat.cast_pow, ZMod.val_natCast, Nat.mod_eq_of_lt (show 3 ^ 2 < _ from hf.1)] at this

theorem tb : ∀ k : Fin 1872, (k : ℕ) = 0 ∨ sr (f 624 k) 624 (3 ^ (k : ℕ)) % f 624 k ≠ 3 ^ 2 := by
  decide +kernel

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a085427.main) := fun h => by
  obtain ⟨k, h0, hk, hp⟩ := h 624 (by norm_num)
  exact (tb ⟨k, hk⟩).elim h0.ne' fun h1 => h1 (ky 624 k h0 (by norm_num) hp)
