-- Credit: @Qwer2077
import OMAReductions.R_oeis_a297995_R1

/-!
# Proof of oeis-a297995.R1.H1

Shows that for every `0 < n ≤ 100000`, the representation count `a n` (number of tuples
`(u, v, x, y, z)` with `u ≤ 1`, `0 < v`, and `4 * u + v ^ 2 + x ^ 3 + y ^ 4 + 2 * z ^ 8 = n`)
satisfies `0 < a n`, and `a n = 1` implies `n` lies in the 16-element exception set.

We maintain a pair `(m1, m2)` of 100,001-bit GMP-native bitmasks tracking sums with at least
1 and at least 2 distinct representations across the five coordinate layers (`z`, `y`, `x`,
`v`, `u`), requiring only 387 bitmask shift-and-or steps.
-/

namespace OMAProofA297995

open OMA.S_oeis_a297995

private def cap : ℕ := (1 <<< 100001) - 1

private def rangeMask : ℕ := ((1 <<< 100000) - 1) <<< 1

private theorem testBit_rangeMask {n : ℕ} (h1 : 0 < n) (h2 : n ≤ 100000) :
    rangeMask.testBit n = true := by
  unfold rangeMask
  rw [Nat.testBit_shiftLeft, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow_sub_one]
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  omega

private def addLayerAux (m1 m2 : ℕ) (f : ℕ → ℕ) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, a1, a2 => (a1, a2)
  | k + 1, a1, a2 =>
    let g := f k
    let s1 := (m1 <<< g) &&& cap
    let s2 := (m2 <<< g) &&& cap
    addLayerAux m1 m2 f k (a1 ||| s1) (a2 ||| s2 ||| (a1 &&& s1))

private def addLayer (f : ℕ → ℕ) (bound : ℕ) (p : ℕ × ℕ) : ℕ × ℕ :=
  addLayerAux p.1 p.2 f bound 0 0

private def LayerRel {α : Type} (S : ℕ → α → Prop) (f : ℕ → ℕ) (lo hi s : ℕ) (p : ℕ × α) : Prop :=
  lo ≤ p.1 ∧ p.1 < hi ∧ f p.1 ≤ s ∧ S (s - f p.1) p.2

private theorem addLayerAux_sound {α : Type} {S : ℕ → α → Prop} {m1 m2 : ℕ} {f : ℕ → ℕ} {hi : ℕ}
    (hm1 : ∀ s, m1.testBit s = true → ∃ t, S s t)
    (hm2 : ∀ s, m2.testBit s = true → ∃ t₁ t₂, t₁ ≠ t₂ ∧ S s t₁ ∧ S s t₂) :
    ∀ (k a1 a2 : ℕ), k ≤ hi →
      (∀ s, a1.testBit s = true → ∃ p, LayerRel S f k hi s p) →
      (∀ s, a2.testBit s = true → ∃ p₁ p₂, p₁ ≠ p₂ ∧ LayerRel S f k hi s p₁ ∧ LayerRel S f k hi s p₂) →
      (∀ s, (addLayerAux m1 m2 f k a1 a2).1.testBit s = true → ∃ p, LayerRel S f 0 hi s p) ∧
      (∀ s, (addLayerAux m1 m2 f k a1 a2).2.testBit s = true →
        ∃ p₁ p₂, p₁ ≠ p₂ ∧ LayerRel S f 0 hi s p₁ ∧ LayerRel S f 0 hi s p₂)
  | 0, a1, a2, _, ha1, ha2 => ⟨ha1, ha2⟩
  | k + 1, a1, a2, hkh, ha1, ha2 => by
    have hklt : k < hi := by omega
    have hshift1 : ∀ s, (((m1 <<< f k) &&& cap).testBit s = true) →
        ∃ t, LayerRel S f k hi s (k, t) := by
      intro s hs
      rw [Nat.testBit_and, Nat.testBit_shiftLeft] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨t, ht⟩ := hm1 (s - f k) hs.1.2
      exact ⟨t, le_rfl, hklt, hs.1.1, ht⟩
    have hshift2 : ∀ s, (((m2 <<< f k) &&& cap).testBit s = true) →
        ∃ t₁ t₂, t₁ ≠ t₂ ∧ LayerRel S f k hi s (k, t₁) ∧ LayerRel S f k hi s (k, t₂) := by
      intro s hs
      rw [Nat.testBit_and, Nat.testBit_shiftLeft] at hs
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hs
      obtain ⟨t₁, t₂, hne, ht₁, ht₂⟩ := hm2 (s - f k) hs.1.2
      exact ⟨t₁, t₂, hne, ⟨le_rfl, hklt, hs.1.1, ht₁⟩, ⟨le_rfl, hklt, hs.1.1, ht₂⟩⟩
    have ha1' : ∀ s, (a1 ||| ((m1 <<< f k) &&& cap)).testBit s = true →
        ∃ p, LayerRel S f k hi s p := by
      intro s hs
      rw [Nat.testBit_or, Bool.or_eq_true] at hs
      rcases hs with h | h
      · obtain ⟨p, hlo, hhi, hle, hS⟩ := ha1 s h
        exact ⟨p, by omega, hhi, hle, hS⟩
      · obtain ⟨t, ht⟩ := hshift1 s h
        exact ⟨(k, t), ht⟩
    have ha2' : ∀ s, (a2 ||| ((m2 <<< f k) &&& cap) ||| (a1 &&& ((m1 <<< f k) &&& cap))).testBit s = true →
        ∃ p₁ p₂, p₁ ≠ p₂ ∧ LayerRel S f k hi s p₁ ∧ LayerRel S f k hi s p₂ := by
      intro s hs
      rw [Nat.testBit_or, Nat.testBit_or, Bool.or_eq_true, Bool.or_eq_true] at hs
      rcases hs with (h | h) | h
      · obtain ⟨p₁, p₂, hne, ⟨hlo1, hhi1, hle1, hS1⟩, ⟨hlo2, hhi2, hle2, hS2⟩⟩ := ha2 s h
        exact ⟨p₁, p₂, hne, ⟨by omega, hhi1, hle1, hS1⟩, ⟨by omega, hhi2, hle2, hS2⟩⟩
      · obtain ⟨t₁, t₂, hne, ht₁, ht₂⟩ := hshift2 s h
        refine ⟨(k, t₁), (k, t₂), ?_, ht₁, ht₂⟩
        intro heq; exact hne (Prod.mk.inj heq).2
      · rw [Nat.testBit_and, Bool.and_eq_true] at h
        obtain ⟨p₁, hlo1, hhi1, hle1, hS1⟩ := ha1 s h.1
        obtain ⟨t₂, ht₂⟩ := hshift1 s h.2
        refine ⟨p₁, (k, t₂), ?_, ⟨by omega, hhi1, hle1, hS1⟩, ht₂⟩
        intro heq
        have : p₁.1 = k := congrArg Prod.fst heq
        omega
    exact addLayerAux_sound hm1 hm2 k _ _ (by omega) ha1' ha2'

private theorem addLayer_sound {α : Type} {S : ℕ → α → Prop} {p : ℕ × ℕ} {f : ℕ → ℕ} {bound : ℕ}
    (hm1 : ∀ s, p.1.testBit s = true → ∃ t, S s t)
    (hm2 : ∀ s, p.2.testBit s = true → ∃ t₁ t₂, t₁ ≠ t₂ ∧ S s t₁ ∧ S s t₂) :
    (∀ s, (addLayer f bound p).1.testBit s = true → ∃ q, LayerRel S f 0 bound s q) ∧
    (∀ s, (addLayer f bound p).2.testBit s = true →
      ∃ q₁ q₂, q₁ ≠ q₂ ∧ LayerRel S f 0 bound s q₁ ∧ LayerRel S f 0 bound s q₂) :=
  addLayerAux_sound hm1 hm2 bound 0 0 le_rfl
    (fun s h => by simp at h) (fun s h => by simp at h)

private def fz (z : ℕ) : ℕ := 2 * z ^ 8
private def fy (y : ℕ) : ℕ := y ^ 4
private def fx (x : ℕ) : ℕ := x ^ 3
private def fv (v : ℕ) : ℕ := (v + 1) ^ 2
private def fu (u : ℕ) : ℕ := 4 * u

private def m0 : ℕ × ℕ := (1, 0)
private def m1 : ℕ × ℕ := addLayer fz 4 m0
private def m2 : ℕ × ℕ := addLayer fy 18 m1
private def m3 : ℕ × ℕ := addLayer fx 47 m2
private def m4 : ℕ × ℕ := addLayer fv 316 m3
private def m5 : ℕ × ℕ := addLayer fu 2 m4

private def S0 (s : ℕ) (_ : Unit) : Prop := s = 0
private def S1 := LayerRel S0 fz 0 4
private def S2 := LayerRel S1 fy 0 18
private def S3 := LayerRel S2 fx 0 47
private def S4 := LayerRel S3 fv 0 316
private def S5 := LayerRel S4 fu 0 2

private theorem m0_sound :
    (∀ s, m0.1.testBit s = true → ∃ t, S0 s t) ∧
    (∀ s, m0.2.testBit s = true → ∃ t₁ t₂, t₁ ≠ t₂ ∧ S0 s t₁ ∧ S0 s t₂) := by
  refine ⟨fun s hs => ⟨(), ?_⟩, fun s hs => by simp [m0] at hs⟩
  change Nat.testBit 1 s = true at hs
  cases s with
  | zero => rfl
  | succ s => simp [Nat.testBit_succ] at hs

private theorem m5_sound :
    (∀ s, m5.1.testBit s = true → ∃ q, S5 s q) ∧
    (∀ s, m5.2.testBit s = true → ∃ q₁ q₂, q₁ ≠ q₂ ∧ S5 s q₁ ∧ S5 s q₂) := by
  have h1 := addLayer_sound (f := fz) (bound := 4) m0_sound.1 m0_sound.2
  have h2 := addLayer_sound (f := fy) (bound := 18) h1.1 h1.2
  have h3 := addLayer_sound (f := fx) (bound := 47) h2.1 h2.2
  have h4 := addLayer_sound (f := fv) (bound := 316) h3.1 h3.2
  exact addLayer_sound (f := fu) (bound := 2) h4.1 h4.2

private def toTuple : ℕ × ℕ × ℕ × ℕ × ℕ × Unit → ℕ × ℕ × ℕ × ℕ × ℕ
  | (u, v, x, y, z, ()) => (u, v + 1, x, y, z)

private theorem toTuple_inj : Function.Injective toTuple := by
  rintro ⟨u1, v1, x1, y1, z1, ⟨⟩⟩ ⟨u2, v2, x2, y2, z2, ⟨⟩⟩ h
  simp only [toTuple, Prod.mk.injEq] at h
  obtain ⟨rfl, hv, rfl, rfl, rfl⟩ := h
  have : v1 = v2 := by omega
  subst this; rfl

private theorem S5_to_P {n : ℕ} {q : ℕ × ℕ × ℕ × ℕ × ℕ × Unit} (hq : S5 n q) :
    P n (toTuple q).1 (toTuple q).2.1 (toTuple q).2.2.1 (toTuple q).2.2.2.1 (toTuple q).2.2.2.2 := by
  rcases q with ⟨u, v, x, y, z, ⟨⟩⟩
  rcases hq with ⟨_, hu, hleu, _, _, hlev, _, _, hlex, _, _, hley, _, _, hlez, hs0⟩
  dsimp only [S0, fu, fv, fx, fy, fz, toTuple, P] at *
  refine ⟨by omega, by omega, ?_⟩
  omega

private theorem finite_reps (n : ℕ) :
    {t : ℕ × ℕ × ℕ × ℕ × ℕ | P n t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2}.Finite := by
  have hfin : (Set.Iic n ×ˢ Set.Iic n ×ˢ Set.Iic n ×ˢ Set.Iic n ×ˢ Set.Iic n).Finite :=
    (Set.finite_Iic n).prod ((Set.finite_Iic n).prod
      ((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n))))
  refine hfin.subset ?_
  rintro ⟨u, v, x, y, z⟩ ⟨_, _, heq⟩
  dsimp only at heq
  simp only [Set.mem_prod, Set.mem_Iic]
  have hv : v ≤ v ^ 2 := Nat.le_self_pow (by omega) v
  have hx : x ≤ x ^ 3 := Nat.le_self_pow (by omega) x
  have hy : y ≤ y ^ 4 := Nat.le_self_pow (by omega) y
  have hz : z ≤ z ^ 8 := Nat.le_self_pow (by omega) z
  omega

private def excList : List ℕ :=
  [1, 398, 496, 498, 500, 1507, 6419, 7843, 7983, 8688, 8947, 9175, 9251, 12923, 12976, 48381]

private def orBits : List ℕ → ℕ → ℕ
  | [], acc => acc
  | x :: xs, acc => orBits xs (acc ||| (1 <<< x))

private theorem orBits_testBit :
    ∀ (xs : List ℕ) (acc n : ℕ),
      (orBits xs acc).testBit n = true → acc.testBit n = true ∨ n ∈ xs
  | [], acc, _, h => Or.inl h
  | x :: xs, acc, n, h => by
    simp only [orBits] at h
    rcases orBits_testBit xs _ n h with h1 | h2
    · rw [Nat.testBit_or, Bool.or_eq_true] at h1
      rcases h1 with ha | hx
      · exact Or.inl ha
      · rw [Nat.testBit_shiftLeft] at hx
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
        have hzero : n - x = 0 := by
          cases hd : n - x with
          | zero => rfl
          | succ m =>
            rw [hd] at hx
            have := hx.2
            simp [Nat.testBit_succ] at this
        have : n = x := by omega
        exact Or.inr (this ▸ List.mem_cons_self ..)
    · exact Or.inr (List.mem_cons_of_mem _ h2)

private def excMask : ℕ := orBits excList 0

private theorem excMask_mem {n : ℕ} (h : excMask.testBit n = true) :
    n ∈ ({1, 398, 496, 498, 500, 1507, 6419, 7843, 7983, 8688, 8947, 9175, 9251, 12923,
      12976, 48381} : Finset ℕ) := by
  rcases orBits_testBit excList 0 n h with h0 | hm
  · simp at h0
  · simp only [excList, List.mem_cons, List.not_mem_nil, or_false] at hm
    simpa [Finset.mem_insert, Finset.mem_singleton] using hm

set_option maxRecDepth 8192 in
private theorem masks_ok :
    (let p := m5
     (p.1 &&& rangeMask == rangeMask) &&
     ((p.2 ||| excMask) &&& rangeMask == rangeMask)) = true := by
  decide +kernel

end OMAProofA297995

theorem OMA.solution : OMA.R_oeis_a297995_R1.H1 := by
  intro n hn0 hnmax
  have hok := OMAProofA297995.masks_ok
  dsimp only at hok
  simp only [Bool.and_eq_true, beq_iff_eq] at hok
  have hr := OMAProofA297995.testBit_rangeMask hn0 hnmax
  have hm1n : OMAProofA297995.m5.1.testBit n = true := by
    have := congrArg (fun k => k.testBit n) hok.1
    rw [hr, Nat.testBit_and, Bool.and_eq_true] at this
    exact this.1
  have hfin := OMAProofA297995.finite_reps n
  refine ⟨?_, ?_⟩
  · obtain ⟨q, hq⟩ := OMAProofA297995.m5_sound.1 n hm1n
    exact (Set.ncard_pos hfin).mpr ⟨OMAProofA297995.toTuple q, OMAProofA297995.S5_to_P hq⟩
  · intro ha1
    have h2or : (OMAProofA297995.m5.2 ||| OMAProofA297995.excMask).testBit n = true := by
      have := congrArg (fun k => k.testBit n) hok.2
      rw [hr, Nat.testBit_and, Bool.and_eq_true] at this
      exact this.1
    rw [Nat.testBit_or, Bool.or_eq_true] at h2or
    rcases h2or with hm2n | hexc
    · exfalso
      obtain ⟨q₁, q₂, hne, hq₁, hq₂⟩ := OMAProofA297995.m5_sound.2 n hm2n
      have htne : OMAProofA297995.toTuple q₁ ≠ OMAProofA297995.toTuple q₂ :=
        fun h => hne (OMAProofA297995.toTuple_inj h)
      have hsub : ({OMAProofA297995.toTuple q₁, OMAProofA297995.toTuple q₂} : Set _) ⊆
          {t : ℕ × ℕ × ℕ × ℕ × ℕ |
            OMA.S_oeis_a297995.P n t.1 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2} := by
        rintro t (rfl | rfl)
        · exact OMAProofA297995.S5_to_P hq₁
        · exact OMAProofA297995.S5_to_P hq₂
      have hle : Set.ncard ({OMAProofA297995.toTuple q₁, OMAProofA297995.toTuple q₂} : Set _) ≤
          OMA.S_oeis_a297995.a n := Set.ncard_le_ncard hsub hfin
      rw [Set.ncard_pair htne, ha1] at hle
      omega
    · exact OMAProofA297995.excMask_mem hexc
