import OMAStatements.S_mo_394169

-- Problem: MathOverflow 394169 (Thue-Morse as the fairest turn taking sequence)
-- Formalization: AI-generated with claude-code (claude-opus-5-5), submitted by @FarzanAhmedHossain
--
-- Answer: no. Counterexample: a = 10010101110001010110 followed by the block
-- 1001011001101001 (the first 16 terms of T) repeated forever. Then a 0 = 1 and a 6 = 0 ≠ T 6.
-- We track the state (V^1, V^2, V^3, V^4, ∑_{i<n} |V^4 a_i|).
-- * For a: the state at time 20 is (0,0,0,-1,88), and each further 16-block maps (0,0,0,-1,W)
--   to (0,0,0,-1,W+56). So ∑_{i<20+16m} |V^4 a_i| = 88 + 56 m.
-- * For T: T (16 m + j) is T j or 1 - T j (j < 16) according to the parity of the digit sum
--   of m; both blocks map (0,0,0,0,W) to (0,0,0,0,W+64). So ∑_{i<16m} |V^4 T_i| = 64 m.
-- Hence at n + 1 = 20 + 16 m with m ≥ 4 the V^4 sum of a is strictly smaller than that of T,
-- so a ≥ T fails at k = 4 and T < a fails.
-- This agrees with the comment by kram1032 on the question, citing arXiv 1602.02284
-- (Thue-Morse is not the fairest sequence). No MathOverflow answer was used.

open OMA.S_mo_394169

namespace OMA.P_mo_394169

lemma adv_succ_succ (a : ℕ → ℕ) (k n : ℕ) :
    adv a (k + 1) (n + 1) = adv a (k + 1) n + adv a k n := by
  simp [adv, Finset.sum_range_succ]

lemma adv_succ_zero (a : ℕ → ℕ) (k : ℕ) : adv a (k + 1) 0 = 0 := by
  simp [adv]

lemma adv1 (a : ℕ → ℕ) (n : ℕ) : adv a 1 (n + 1) = adv a 1 n + (-1) ^ (a n + 1) :=
  adv_succ_succ a 0 n
lemma adv2 (a : ℕ → ℕ) (n : ℕ) : adv a 2 (n + 1) = adv a 2 n + adv a 1 n :=
  adv_succ_succ a 1 n
lemma adv3 (a : ℕ → ℕ) (n : ℕ) : adv a 3 (n + 1) = adv a 3 n + adv a 2 n :=
  adv_succ_succ a 2 n
lemma adv4 (a : ℕ → ℕ) (n : ℕ) : adv a 4 (n + 1) = adv a 4 n + adv a 3 n :=
  adv_succ_succ a 3 n

lemma adv1z (a : ℕ → ℕ) : adv a 1 0 = 0 := adv_succ_zero a 0
lemma adv2z (a : ℕ → ℕ) : adv a 2 0 = 0 := adv_succ_zero a 1
lemma adv3z (a : ℕ → ℕ) : adv a 3 0 = 0 := adv_succ_zero a 2
lemma adv4z (a : ℕ → ℕ) : adv a 4 0 = 0 := adv_succ_zero a 3

/-- One time step of the state `(V^1, V^2, V^3, V^4, W)` on reading the turn `x`. -/
def step (s : ℤ × ℤ × ℤ × ℤ × ℤ) (x : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (s.1 + (-1) ^ (x + 1), s.2.1 + s.1, s.2.2.1 + s.2.1, s.2.2.2.1 + s.2.2.1,
    s.2.2.2.2 + |s.2.2.2.1|)

/-- The state of the sequence `a` at time `n`. -/
def st (a : ℕ → ℕ) (n : ℕ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (adv a 1 n, adv a 2 n, adv a 3 n, adv a 4 n, ∑ i ∈ Finset.range n, |adv a 4 i|)

lemma st_zero (a : ℕ → ℕ) : st a 0 = (0, 0, 0, 0, 0) := by
  simp only [st, adv1z, adv2z, adv3z, adv4z, Finset.sum_range_zero]

lemma st_succ (a : ℕ → ℕ) (n : ℕ) : st a (n + 1) = step (st a n) (a n) := by
  simp only [st, step, adv1, adv2, adv3, adv4, Finset.sum_range_succ]

lemma st_add (a : ℕ → ℕ) (n : ℕ) : ∀ j : ℕ,
    st a (n + j) = ((List.range j).map (fun i => a (n + i))).foldl step (st a n)
  | 0 => by simp
  | j + 1 => by
    rw [← Nat.add_assoc, st_succ, st_add a n j, List.range_succ, List.map_append,
      List.foldl_append]
    rfl

/-- Add `c` to the last coordinate. -/
def addW (s : ℤ × ℤ × ℤ × ℤ × ℤ) (c : ℤ) : ℤ × ℤ × ℤ × ℤ × ℤ :=
  (s.1, s.2.1, s.2.2.1, s.2.2.2.1, s.2.2.2.2 + c)

lemma addW_mk (a b c d w e : ℤ) : addW (a, b, c, d, w) e = (a, b, c, d, w + e) := rfl

lemma zero_addW (a b c d w : ℤ) : (a, b, c, d, w) = addW (a, b, c, d, 0) w := by
  rw [addW_mk, zero_add]

lemma step_addW (s : ℤ × ℤ × ℤ × ℤ × ℤ) (c : ℤ) (x : ℕ) :
    step (addW s c) x = addW (step s x) c := by
  obtain ⟨a, b, d, e, w⟩ := s
  show (a + (-1) ^ (x + 1), b + a, d + b, e + d, w + c + |e|)
    = (a + (-1) ^ (x + 1), b + a, d + b, e + d, w + |e| + c)
  rw [add_right_comm w c |e|]

lemma foldl_addW : ∀ (L : List ℕ) (s : ℤ × ℤ × ℤ × ℤ × ℤ) (c : ℤ),
    L.foldl step (addW s c) = addW (L.foldl step s) c
  | [], _, _ => rfl
  | x :: L, s, c => by
    rw [List.foldl_cons, List.foldl_cons, step_addW, foldl_addW L]

/-! ## Binary digit sums and the Thue-Morse sequence -/

/-- Binary digit sum. -/
def ds (n : ℕ) : ℕ := (Nat.digits 2 n).sum

lemma T_eq (n : ℕ) : T n = if Even (ds n) then 1 else 0 := rfl

lemma ds_zero : ds 0 = 0 := by simp [ds]

lemma ds_two (m r : ℕ) (hr : r < 2) : ds (2 * m + r) = r + ds m := by
  rcases Nat.eq_zero_or_pos (2 * m + r) with h | h
  · have hm : m = 0 := by omega
    have hr0 : r = 0 := by omega
    subst hm hr0
    simp [ds]
  · unfold ds
    rw [Nat.digits_def' (by norm_num : 1 < 2) h, List.sum_cons]
    have h1 : (2 * m + r) % 2 = r := by omega
    have h2 : (2 * m + r) / 2 = m := by omega
    rw [h1, h2]

lemma ds_step (n : ℕ) : ds n = n % 2 + ds (n / 2) := by
  have e := ds_two (n / 2) (n % 2) (Nat.mod_lt _ (by norm_num))
  rwa [Nat.div_add_mod] at e

lemma ds_pow : ∀ k m j : ℕ, j < 2 ^ k → ds (2 ^ k * m + j) = ds m + ds j
  | 0, m, j, hj => by
    have : j = 0 := by rw [pow_zero] at hj; omega
    subst this
    simp [ds_zero]
  | k + 1, m, j, hj => by
    have hp : (2 : ℕ) ^ (k + 1) = 2 * 2 ^ k := by ring
    have hj2 : j / 2 < 2 ^ k := by
      rw [hp] at hj
      generalize 2 ^ k = p at hj ⊢
      omega
    have e1 : 2 ^ (k + 1) * m + j = 2 * (2 ^ k * m + j / 2) + j % 2 := by
      rw [hp, mul_assoc]
      generalize 2 ^ k * m = x
      omega
    rw [e1, ds_two (2 ^ k * m + j / 2) (j % 2) (Nat.mod_lt _ (by norm_num)),
      ds_pow k m (j / 2) hj2, ds_step j]
    ring

lemma ds_lt16 (j : ℕ) (hj : j < 16) : ds j = j % 2 + j / 2 % 2 + j / 4 % 2 + j / 8 % 2 := by
  rw [ds_step j, ds_step (j / 2), ds_step (j / 2 / 2), ds_step (j / 2 / 2 / 2)]
  have h0 : j / 2 / 2 / 2 / 2 = 0 := by omega
  rw [h0, ds_zero]
  omega

lemma T_small (j : ℕ) (hj : j < 16) :
    T j = if Even (j % 2 + j / 2 % 2 + j / 4 % 2 + j / 8 % 2) then 1 else 0 := by
  rw [T_eq, ds_lt16 j hj]

lemma T_le (x : ℕ) : T x ≤ 1 := by
  unfold T
  split <;> omega

/-- `T (16 m + j)` for `j < 16` is `T j` or its complement, by the parity of `ds m`. -/
lemma T_block (m j : ℕ) (hj : j < 16) :
    T (16 * m + j) = if Even (ds m) then T j else 1 - T j := by
  have h16 : (2 : ℕ) ^ 4 = 16 := by norm_num
  have h := ds_pow 4 m j (by rw [h16]; exact hj)
  rw [h16] at h
  rw [T_eq, T_eq, h]
  by_cases hm : Even (ds m) <;> by_cases hj' : Even (ds j) <;> simp [hm, hj', Nat.even_add]

/-- The first 16 terms of `T`: the asker's `1001011001101001` (a control). -/
def TB : List ℕ := [1, 0, 0, 1, 0, 1, 1, 0, 0, 1, 1, 0, 1, 0, 0, 1]

/-- The complemented block. -/
def CB : List ℕ := [0, 1, 1, 0, 1, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0]

lemma T_list : (List.range 16).map T = TB := by
  rw [List.map_congr_left (fun j hj => T_small j (List.mem_range.mp hj))]
  decide

lemma CB_list : (List.range 16).map (fun i => 1 - T i) = CB := by
  have h : ∀ j ∈ List.range 16, 1 - T j =
      1 - (if Even (j % 2 + j / 2 % 2 + j / 4 % 2 + j / 8 % 2) then 1 else 0) :=
    fun j hj => by rw [T_small j (List.mem_range.mp hj)]
  rw [List.map_congr_left h]
  decide

lemma hTblk (m : ℕ) :
    (List.range 16).map (fun i => T (16 * m + i)) = if Even (ds m) then TB else CB := by
  rw [List.map_congr_left (fun i hi => T_block m i (List.mem_range.mp hi))]
  by_cases h : Even (ds m)
  · simp only [h, ↓reduceIte]
    exact T_list
  · simp only [h, ↓reduceIte]
    exact CB_list

lemma F1 : TB.foldl step (0, 0, 0, 0, 0) = (0, 0, 0, 0, 64) := by decide
lemma F2 : CB.foldl step (0, 0, 0, 0, 0) = (0, 0, 0, 0, 64) := by decide
lemma F3 : TB.foldl step (0, 0, 0, -1, 0) = (0, 0, 0, -1, 56) := by decide

lemma stT : ∀ m : ℕ, st T (16 * m) = (0, 0, 0, 0, 64 * (m : ℤ))
  | 0 => by simp [st_zero]
  | m + 1 => by
    rw [show 16 * (m + 1) = 16 * m + 16 by ring, st_add, stT m, hTblk m,
      zero_addW 0 0 0 0 (64 * (m : ℤ)), foldl_addW]
    have e : (64 : ℤ) + 64 * (m : ℤ) = 64 * ((m + 1 : ℕ) : ℤ) := by push_cast; ring
    by_cases h : Even (ds m)
    · rw [if_pos h, F1, addW_mk, e]
    · rw [if_neg h, F2, addW_mk, e]

/-! ## The counterexample -/

/-- `10010101110001010110` followed by the block `1001011001101001` repeated. -/
def A (n : ℕ) : ℕ :=
  if n < 20 then [1, 0, 0, 1, 0, 1, 0, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 1, 0].getD n 0
  else T ((n + 12) % 16)

lemma A_zero : A 0 = 1 := by decide

lemma A_le (n : ℕ) : A n ≤ 1 := by
  by_cases hn : n < 20
  · interval_cases n <;> decide
  · unfold A
    rw [if_neg hn]
    exact T_le _

lemma A_ne : A ≠ T := by
  intro h
  have h6 := congrFun h 6
  have hT6 : T 6 = 1 := by rw [T_small 6 (by norm_num)]; decide
  have hA6 : A 6 = 0 := by decide
  omega

lemma A_blk (m i : ℕ) (hi : i < 16) : A (20 + 16 * m + i) = T i := by
  unfold A
  rw [if_neg (show ¬ (20 + 16 * m + i < 20) by omega)]
  congr 1
  omega

lemma hAblk (m : ℕ) : (List.range 16).map (fun i => A (20 + 16 * m + i)) = TB := by
  rw [List.map_congr_left (fun i hi => A_blk m i (List.mem_range.mp hi))]
  exact T_list

lemma F4 : ((List.range 20).map (fun i => A (0 + i))).foldl step (0, 0, 0, 0, 0)
    = (0, 0, 0, -1, 88) := by decide

lemma stA : ∀ m : ℕ, st A (20 + 16 * m) = (0, 0, 0, -1, 88 + 56 * (m : ℤ))
  | 0 => by
    rw [show 20 + 16 * 0 = 0 + 20 from rfl, st_add, st_zero, F4]
    try simp
  | m + 1 => by
    rw [show 20 + 16 * (m + 1) = 20 + 16 * m + 16 by ring, st_add, stA m, hAblk m,
      zero_addW 0 0 0 (-1) (88 + 56 * (m : ℤ)), foldl_addW, F3, addW_mk]
    have e : (56 : ℤ) + (88 + 56 * (m : ℤ)) = 88 + 56 * ((m + 1 : ℕ) : ℤ) := by
      push_cast; ring
    rw [e]

end OMA.P_mo_394169

open OMA.P_mo_394169 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_394169.main) := by
  intro h
  have hA := h A A_le A_zero A_ne
  unfold seqLt seqGe at hA
  obtain ⟨N, -, hall⟩ := hA.1 4 (by norm_num)
  have hm : (4 : ℤ) ≤ ((N + 4 : ℕ) : ℤ) := by omega
  have key := hall (19 + 16 * (N + 4)) (by omega)
  rw [show 19 + 16 * (N + 4) + 1 = 20 + 16 * (N + 4) by omega] at key
  have eA : ∑ i ∈ Finset.range (20 + 16 * (N + 4)), |adv A 4 i| = 88 + 56 * ((N + 4 : ℕ) : ℤ) := by
    have := stA (N + 4)
    simp only [st, Prod.mk.injEq] at this
    exact this.2.2.2.2
  have eT : ∑ i ∈ Finset.range (16 * (N + 4 + 1)), |adv T 4 i| = 64 * ((N + 4 + 1 : ℕ) : ℤ) := by
    have := stT (N + 4 + 1)
    simp only [st, Prod.mk.injEq] at this
    exact this.2.2.2.2
  have mono : ∑ i ∈ Finset.range (16 * (N + 4 + 1)), |adv T 4 i|
      ≤ ∑ i ∈ Finset.range (20 + 16 * (N + 4)), |adv T 4 i| :=
    Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_subset_range.mpr (by omega))
      (fun i _ _ => abs_nonneg _)
  rw [eA] at key
  rw [eT] at mono
  push_cast at hm key mono
  linarith
