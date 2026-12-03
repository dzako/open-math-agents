import OMAStatements.S_mo_161249
import Mathlib.Topology.Baire.LocallyCompactRegular
import Mathlib.Topology.MetricSpace.Basic
import Mathlib.Topology.Compactness.Compact
import Mathlib.Data.Finset.Interval
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Tactic

namespace OMA.S_mo_161249.Proof

open OMA.S_mo_161249

/-! ### 1. Chacon blocks and combinatorial properties -/

/-- The `k`-th Chacon word: `B₀ = [false]`, `B_{k+1} = B_k ++ B_k ++ [true] ++ B_k`. -/
def chaconBlock : ℕ → List Bool
  | 0 => [false]
  | k + 1 => chaconBlock k ++ chaconBlock k ++ [true] ++ chaconBlock k

/-- Length `h_k` of the `k`-th Chacon word. -/
def chaconLen (k : ℕ) : ℕ := (chaconBlock k).length

lemma chaconLen_zero : chaconLen 0 = 1 := rfl

lemma chaconLen_succ (k : ℕ) : chaconLen (k + 1) = 3 * chaconLen k + 1 := by
  simp only [chaconLen, chaconBlock, List.length_append, List.length_cons, List.length_nil]
  omega

lemma chaconLen_ge (k : ℕ) : k + 1 ≤ chaconLen k := by
  induction k with
  | zero => simp [chaconLen_zero]
  | succ k ih => rw [chaconLen_succ]; omega

lemma chaconLen_pos (k : ℕ) : 0 < chaconLen k := by
  have := chaconLen_ge k; omega

lemma chaconLen_mono {j k : ℕ} (h : j ≤ k) : chaconLen j ≤ chaconLen k := by
  induction h with
  | refl => exact le_rfl
  | step _ ih => rw [chaconLen_succ]; omega

/-- `OccursIn w u pos` means the word `w` occurs contiguously in `u` starting at index `pos`. -/
structure OccursIn (w u : List Bool) (pos : ℕ) : Prop where
  bound : pos + w.length ≤ u.length
  get : ∀ i (hi : i < w.length), u[pos + i]'(by omega) = w[i]

lemma OccursIn.refl (w : List Bool) : OccursIn w w 0 :=
  ⟨by omega, fun i hi => by simp⟩

lemma OccursIn.trans {w v u : List Bool} {p q : ℕ}
    (h1 : OccursIn w v p) (h2 : OccursIn v u q) : OccursIn w u (q + p) := by
  refine ⟨by have := h1.1; have := h2.1; omega, fun i hi => ?_⟩
  have hpi : p + i < v.length := by have := h1.1; omega
  have h1' := h1.2 i hi
  have h2' := h2.2 (p + i) hpi
  have heq : q + p + i = q + (p + i) := by omega
  calc
    u[q + p + i]'(by have := h1.1; have := h2.1; omega)
        = u[q + (p + i)]'(by have := h1.1; have := h2.1; omega) := by congr 1
    _ = v[p + i]'hpi := h2'
    _ = w[i]'hi := h1'

lemma occursIn_chaconBlock_slot0 (k : ℕ) :
    OccursIn (chaconBlock k) (chaconBlock (k + 1)) 0 := by
  have hlen : (chaconBlock (k + 1)).length = 3 * (chaconBlock k).length + 1 := chaconLen_succ k
  refine ⟨by omega, fun i hi => ?_⟩
  simp only [chaconBlock, Nat.zero_add]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_left hi]

lemma occursIn_chaconBlock_slot1 (k : ℕ) :
    OccursIn (chaconBlock k) (chaconBlock (k + 1)) (chaconLen k) := by
  have hlen : (chaconBlock (k + 1)).length = 3 * (chaconBlock k).length + 1 := chaconLen_succ k
  refine ⟨by unfold chaconLen; omega, fun i hi => ?_⟩
  simp only [chaconBlock, chaconLen]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_left (by simp; omega)]
  rw [List.getElem_append_right (by omega)]
  congr 1; omega

lemma occursIn_chaconBlock_slot2 (k : ℕ) :
    OccursIn (chaconBlock k) (chaconBlock (k + 1)) (2 * chaconLen k + 1) := by
  have hlen : (chaconBlock (k + 1)).length = 3 * (chaconBlock k).length + 1 := chaconLen_succ k
  refine ⟨by unfold chaconLen; omega, fun i hi => ?_⟩
  simp only [chaconBlock, chaconLen]
  rw [List.getElem_append_right (by simp; omega)]
  congr 1; simp; omega

lemma occursIn_chaconBlock_prefix {j k : ℕ} (h : j ≤ k) :
    OccursIn (chaconBlock j) (chaconBlock k) 0 := by
  induction h with
  | refl => exact OccursIn.refl _
  | step _ ih =>
    simpa using ih.trans (occursIn_chaconBlock_slot0 _)

lemma occursIn_chaconBlock_suffix {j k : ℕ} (h : j ≤ k) :
    OccursIn (chaconBlock j) (chaconBlock k) (chaconLen k - chaconLen j) := by
  induction h with
  | refl => simpa using OccursIn.refl (chaconBlock j)
  | @step m hm ih =>
    have htr := ih.trans (occursIn_chaconBlock_slot2 m)
    have hm' : chaconLen j ≤ chaconLen m := chaconLen_mono hm
    have hsucc : chaconLen (m + 1) = 3 * chaconLen m + 1 := chaconLen_succ m
    have heq : 2 * chaconLen m + 1 + (chaconLen m - chaconLen j) =
        chaconLen (m + 1) - chaconLen j := by omega
    rwa [heq] at htr

/-- Every contiguous window of length `2 * h_k` inside `B_N` (`N ≥ k`) contains a copy of `B_k`. -/
lemma chaconBlock_contains_block {k N : ℕ} (h : k ≤ N) :
    ∀ p : ℕ, p + 2 * chaconLen k ≤ chaconLen N →
      ∃ q : ℕ, p ≤ q ∧ q + chaconLen k ≤ p + 2 * chaconLen k ∧
        OccursIn (chaconBlock k) (chaconBlock N) q := by
  induction h with
  | refl =>
    intro p hp
    have := chaconLen_pos k
    omega
  | @step m hm ih =>
    intro p hp
    have hkm : chaconLen k ≤ chaconLen m := chaconLen_mono hm
    have hsucc : chaconLen m.succ = 3 * chaconLen m + 1 := chaconLen_succ m
    by_cases h1 : p + 2 * chaconLen k ≤ chaconLen m
    · rcases ih p h1 with ⟨q, hqp, hqend, hocc⟩
      exact ⟨q, hqp, hqend, by simpa using hocc.trans (occursIn_chaconBlock_slot0 m)⟩
    · by_cases h2 : p < chaconLen m
      · by_cases h2a : chaconLen m ≤ p + chaconLen k
        · refine ⟨chaconLen m, by omega, by omega, ?_⟩
          simpa using (occursIn_chaconBlock_prefix hm).trans (occursIn_chaconBlock_slot1 m)
        · refine ⟨chaconLen m - chaconLen k, by omega, by omega, ?_⟩
          simpa using (occursIn_chaconBlock_suffix hm).trans (occursIn_chaconBlock_slot0 m)
      · by_cases h3 : p + 2 * chaconLen k ≤ 2 * chaconLen m
        · rcases ih (p - chaconLen m) (by omega) with ⟨q, hqp, hqend, hocc⟩
          refine ⟨chaconLen m + q, by omega, by omega, ?_⟩
          exact hocc.trans (occursIn_chaconBlock_slot1 m)
        · by_cases h4 : p ≤ 2 * chaconLen m
          · by_cases h4a : 2 * chaconLen m + 1 ≤ p + chaconLen k
            · refine ⟨2 * chaconLen m + 1, by omega, by omega, ?_⟩
              simpa using (occursIn_chaconBlock_prefix hm).trans (occursIn_chaconBlock_slot2 m)
            · refine ⟨2 * chaconLen m - chaconLen k, by omega, by omega, ?_⟩
              have htr := (occursIn_chaconBlock_suffix hm).trans (occursIn_chaconBlock_slot1 m)
              have heq : chaconLen m + (chaconLen m - chaconLen k) =
                  2 * chaconLen m - chaconLen k := by omega
              rwa [heq] at htr
          · rcases ih (p - (2 * chaconLen m + 1)) (by omega) with ⟨q, hqp, hqend, hocc⟩
            refine ⟨2 * chaconLen m + 1 + q, by omega, by omega, ?_⟩
            exact hocc.trans (occursIn_chaconBlock_slot2 m)

/-- Cumulative length `D₀(k, r) = ∑_{j < r} h_{k+j}`. -/
def sumLen (k : ℕ) : ℕ → ℕ
  | 0 => 0
  | r + 1 => sumLen k r + chaconLen (k + r)

lemma sumLen_pos {k r : ℕ} (hr : 0 < r) : 0 < sumLen k r := by
  cases r with
  | zero => omega
  | succ r =>
    simp only [sumLen]
    have := chaconLen_pos (k + r)
    omega

/-- Key sumset lemma: for every `t ∈ [0, r]`, `B_{k+r}` contains two copies of `B_k` at
positions `p₁, p₂` separated by exact offset `sumLen k r + t`. -/
lemma chaconBlock_sumset (k : ℕ) :
    ∀ r t : ℕ, t ≤ r →
      ∃ p₁ p₂ : ℕ,
        OccursIn (chaconBlock k) (chaconBlock (k + r)) p₁ ∧
        OccursIn (chaconBlock k) (chaconBlock (k + r)) p₂ ∧
        p₂ = p₁ + sumLen k r + t := by
  intro r
  induction r with
  | zero =>
    intro t ht
    have ht0 : t = 0 := by omega
    subst ht0
    exact ⟨0, 0, OccursIn.refl _, OccursIn.refl _, by simp [sumLen]⟩
  | succ r ih =>
    intro t ht
    by_cases htr : t ≤ r
    · rcases ih t htr with ⟨p₁, p₂, h1, h2, hdiff⟩
      refine ⟨p₁, chaconLen (k + r) + p₂, ?_, ?_, ?_⟩
      · simpa [Nat.add_assoc] using h1.trans (occursIn_chaconBlock_slot0 (k + r))
      · simpa [Nat.add_assoc] using h2.trans (occursIn_chaconBlock_slot1 (k + r))
      · simp only [sumLen]; omega
    · have hteq : t = r + 1 := by omega
      subst hteq
      rcases ih r le_rfl with ⟨p₁, p₂, h1, h2, hdiff⟩
      refine ⟨chaconLen (k + r) + p₁, 2 * chaconLen (k + r) + 1 + p₂, ?_, ?_, ?_⟩
      · simpa [Nat.add_assoc] using h1.trans (occursIn_chaconBlock_slot1 (k + r))
      · simpa [Nat.add_assoc] using h2.trans (occursIn_chaconBlock_slot2 (k + r))
      · simp only [sumLen]; omega

/-! ### 2. The Chacon subshift `ChaconX` and its explicit witness -/

/-- The finite contiguous word `x(a), x(a+1), ..., x(a+L-1)`. -/
def window (x : ℤ → Bool) (a : ℤ) (L : ℕ) : List Bool :=
  List.ofFn (fun i : Fin L => x (a + (i : ℕ)))

lemma window_length (x : ℤ → Bool) (a : ℤ) (L : ℕ) : (window x a L).length = L := by
  simp [window]

lemma window_getElem (x : ℤ → Bool) (a : ℤ) (L : ℕ) (i : ℕ) (hi : i < L) :
    (window x a L)[i]'(by rw [window_length]; exact hi) = x (a + i) := by
  simp [window]

/-- A finite word is allowed in the Chacon subshift if it occurs in some `B_k`. -/
def IsAllowed (w : List Bool) : Prop :=
  ∃ k pos, OccursIn w (chaconBlock k) pos

/-- The Chacon subshift as a subset of `ℤ → Bool`. -/
def chaconSet : Set (ℤ → Bool) :=
  {x | ∀ (a : ℤ) (L : ℕ), IsAllowed (window x a L)}

lemma isClosed_chaconSet : IsClosed chaconSet := by
  rw [← isOpen_compl_iff, isOpen_iff_mem_nhds]
  intro x hx
  simp only [Set.mem_compl_iff, chaconSet, Set.mem_ofPred_eq, not_forall] at hx
  rcases hx with ⟨a, L, hnot⟩
  let s : Set (ℤ → Bool) := ⋂ i : Fin L, (fun y : ℤ → Bool => y (a + (i : ℕ))) ⁻¹' {x (a + (i : ℕ))}
  have hs_open : IsOpen s :=
    isOpen_iInter_of_finite fun i =>
      (isOpen_discrete _).preimage (continuous_apply (a + (i : ℕ)))
  have hx_mem : x ∈ s := Set.mem_iInter.mpr fun _ => rfl
  have hs_sub : s ⊆ chaconSetᶜ := by
    intro y hy hy_mem
    have hwin : window y a L = window x a L := by
      apply List.ext_getElem (by simp [window_length])
      intro i hi _
      have hiL : i < L := by simpa [window_length] using hi
      rw [window_getElem y a L i hiL, window_getElem x a L i hiL]
      exact Set.mem_iInter.mp hy ⟨i, hiL⟩
    exact hnot (hwin ▸ hy_mem a L)
  exact Filter.mem_of_superset (hs_open.mem_nhds hx_mem) hs_sub

/-- Explicit bi-infinite Chacon sequence obtained by gluing suffixes on `ℤ_{<0}` and prefixes
on `ℤ_{≥0}` of `B_k`. -/
def chaconBase (n : ℤ) : Bool :=
  if h : 0 ≤ n then
    (chaconBlock n.toNat)[n.toNat]'(by have := chaconLen_ge n.toNat; unfold chaconLen at this; omega)
  else
    let m := (-n).toNat
    (chaconBlock m)[chaconLen m - m]'(by
      have hm1 : 1 ≤ m := by omega
      have hlen : m + 1 ≤ chaconLen m := chaconLen_ge m
      unfold chaconLen at *; omega)

lemma chaconBase_nonneg {k : ℕ} {n : ℤ} (h0 : 0 ≤ n) (hn : n < chaconLen k) :
    chaconBase n = (chaconBlock k)[n.toNat]'(by unfold chaconLen at hn; omega) := by
  simp only [chaconBase, dif_pos h0]
  have h1 : n.toNat < chaconLen n.toNat := by have := chaconLen_ge n.toNat; omega
  have h2 : n.toNat < chaconLen k := by omega
  by_cases hle : n.toNat ≤ k
  · have hpre := (occursIn_chaconBlock_prefix hle).2 n.toNat h1
    calc
      (chaconBlock n.toNat)[n.toNat]'h1
          = (chaconBlock k)[0 + n.toNat]'(by unfold chaconLen at h2; omega) := hpre.symm
      _ = (chaconBlock k)[n.toNat]'h2 := by congr 1; omega
  · have hle' : k ≤ n.toNat := by omega
    have hpre := (occursIn_chaconBlock_prefix hle').2 n.toNat h2
    calc
      (chaconBlock n.toNat)[n.toNat]'h1
          = (chaconBlock n.toNat)[0 + n.toNat]'(by unfold chaconLen at h1; omega) := by
            congr 1; omega
      _ = (chaconBlock k)[n.toNat]'h2 := hpre

lemma chaconBase_neg {k : ℕ} {n : ℤ} (h0 : n < 0) (hn : -(chaconLen k : ℤ) ≤ n) :
    chaconBase n = (chaconBlock k)[chaconLen k - (-n).toNat]'(by
      have : 1 ≤ (-n).toNat := by omega
      have : (-n).toNat ≤ chaconLen k := by omega
      unfold chaconLen at *; omega) := by
  have hnot : ¬ (0 ≤ n) := by omega
  simp only [chaconBase, dif_neg hnot]
  set m := (-n).toNat
  have hm1 : 1 ≤ m := by omega
  have hmle : m ≤ chaconLen k := by omega
  have hm_lt : m < chaconLen m := by have := chaconLen_ge m; omega
  by_cases hle : m ≤ k
  · have hsuf := (occursIn_chaconBlock_suffix hle).2 (chaconLen m - m) (by
      unfold chaconLen at *; omega)
    have hmk : chaconLen m ≤ chaconLen k := chaconLen_mono hle
    have heq : chaconLen k - chaconLen m + (chaconLen m - m) = chaconLen k - m := by omega
    rw [← hsuf]
    congr 1
  · have hle' : k ≤ m := by omega
    have hsuf := (occursIn_chaconBlock_suffix hle').2 (chaconLen k - m) (by
      unfold chaconLen at *; omega)
    have hkm : chaconLen k ≤ chaconLen m := chaconLen_mono hle'
    have heq : chaconLen m - chaconLen k + (chaconLen k - m) = chaconLen m - m := by omega
    rw [← hsuf]
    congr 1
    exact heq.symm

lemma chaconBase_mem : chaconBase ∈ chaconSet := by
  intro a L
  let k := a.natAbs + L
  have hk_ge : a.natAbs + L + 1 ≤ chaconLen k := chaconLen_ge k
  let pos : ℕ := (a + (chaconLen k : ℤ)).toNat
  have hpos_le : pos + L ≤ 2 * chaconLen k := by omega
  have hlen1 : (chaconBlock (k + 1)).length = 3 * chaconLen k + 1 := chaconLen_succ k
  refine ⟨k + 1, pos, by rw [window_length]; omega, fun i hi => ?_⟩
  have hiL : i < L := by simpa [window_length] using hi
  rw [window_getElem chaconBase a L i hiL]
  by_cases hlt : pos + i < chaconLen k
  · have hslot := (occursIn_chaconBlock_slot0 k).2 (pos + i) (by unfold chaconLen at hlt; exact hlt)
    have hneg : a + (i : ℤ) < 0 := by omega
    have hge : -(chaconLen k : ℤ) ≤ a + (i : ℤ) := by omega
    rw [chaconBase_neg hneg hge]
    have hEqL : pos + i = 0 + (pos + i) := by omega
    have hEqR : chaconLen k - (-(a + (i : ℤ))).toNat = pos + i := by omega
    calc
      (chaconBlock (k + 1))[pos + i]'(by omega)
          = (chaconBlock (k + 1))[0 + (pos + i)]'(by omega) := by congr 1
      _ = (chaconBlock k)[pos + i]'(by unfold chaconLen at hlt; exact hlt) := hslot
      _ = (chaconBlock k)[chaconLen k - (-(a + (i : ℤ))).toNat]'(by unfold chaconLen at *; omega) := by
          congr 1; exact hEqR.symm
  · have hge0 : 0 ≤ a + (i : ℤ) := by omega
    have hlt2 : a + (i : ℤ) < chaconLen k := by omega
    have hidx : pos + i - chaconLen k < chaconLen k := by omega
    have hslot := (occursIn_chaconBlock_slot1 k).2 (pos + i - chaconLen k)
      (by unfold chaconLen at hidx; exact hidx)
    rw [chaconBase_nonneg hge0 hlt2]
    have heq1 : pos + i = chaconLen k + (pos + i - chaconLen k) := by omega
    have heq2 : pos + i - chaconLen k = (a + (i : ℤ)).toNat := by omega
    calc
      (chaconBlock (k + 1))[pos + i]'(by omega)
          = (chaconBlock (k + 1))[chaconLen k + (pos + i - chaconLen k)]'(by omega) := by congr 1
      _ = (chaconBlock k)[pos + i - chaconLen k]'(by unfold chaconLen at hidx; exact hidx) := hslot
      _ = (chaconBlock k)[(a + (i : ℤ)).toNat]'(by unfold chaconLen at *; omega) := by congr 1

/-- The Chacon subshift subtype of `ℤ → Bool`. -/
abbrev ChaconX : Type := {x : ℤ → Bool // x ∈ chaconSet}

instance : Nonempty ChaconX := ⟨⟨chaconBase, chaconBase_mem⟩⟩

instance : CompactSpace ChaconX := isCompact_iff_compactSpace.mp isClosed_chaconSet.isCompact

instance : TotallyDisconnectedSpace ChaconX := Subtype.totallyDisconnectedSpace

/-! ### 3. Ultrametric on `ChaconX` compatible with the product topology -/

section Ultrametric

open Classical

/-- Least radius `m : ℕ` where two distinct bi-infinite sequences disagree on `[-m, m]`. -/
noncomputable def firstDiff (x y : ℤ → Bool) (h : x ≠ y) : ℕ :=
  Nat.find (show ∃ m : ℕ, ∃ i : ℤ, i.natAbs ≤ m ∧ x i ≠ y i from by
    rcases Function.ne_iff.mp h with ⟨i, hi⟩
    exact ⟨i.natAbs, i, le_rfl, hi⟩)

/-- Ultrametric distance on `ℤ → Bool`. -/
noncomputable def seqDist (x y : ℤ → Bool) : ℝ :=
  if h : x = y then 0 else (1 / 2 : ℝ) ^ firstDiff x y h

lemma seqDist_self (x : ℤ → Bool) : seqDist x x = 0 := dif_pos rfl

lemma seqDist_nonneg (x y : ℤ → Bool) : 0 ≤ seqDist x y := by
  unfold seqDist
  split_ifs
  · exact le_rfl
  · positivity

lemma eq_of_seqDist_eq_zero {x y : ℤ → Bool} (h : seqDist x y = 0) : x = y := by
  by_contra hne
  rw [seqDist, dif_neg hne] at h
  have hpos : (0 : ℝ) < (1 / 2 : ℝ) ^ firstDiff x y hne := by positivity
  linarith

lemma firstDiff_spec {x y : ℤ → Bool} (h : x ≠ y) :
    ∃ i : ℤ, i.natAbs ≤ firstDiff x y h ∧ x i ≠ y i :=
  Nat.find_spec (show ∃ m : ℕ, ∃ i : ℤ, i.natAbs ≤ m ∧ x i ≠ y i from by
    rcases Function.ne_iff.mp h with ⟨i, hi⟩
    exact ⟨i.natAbs, i, le_rfl, hi⟩)

lemma firstDiff_min {x y : ℤ → Bool} (h : x ≠ y) {m : ℕ}
    (hm : ∃ i : ℤ, i.natAbs ≤ m ∧ x i ≠ y i) : firstDiff x y h ≤ m :=
  Nat.find_min' _ hm

lemma firstDiff_comm {x y : ℤ → Bool} (h : x ≠ y) :
    firstDiff x y h = firstDiff y x h.symm := by
  apply le_antisymm
  · rcases firstDiff_spec h.symm with ⟨i, hi, hne⟩
    exact firstDiff_min h ⟨i, hi, hne.symm⟩
  · rcases firstDiff_spec h with ⟨i, hi, hne⟩
    exact firstDiff_min h.symm ⟨i, hi, hne.symm⟩

lemma seqDist_comm (x y : ℤ → Bool) : seqDist x y = seqDist y x := by
  by_cases h : x = y
  · subst h; rfl
  · rw [seqDist, dif_neg h, seqDist, dif_neg (Ne.symm h), firstDiff_comm h]

lemma seqDist_lt_pow_iff (x y : ℤ → Bool) (m : ℕ) :
    seqDist x y < (1 / 2 : ℝ) ^ m ↔ ∀ i : ℤ, i.natAbs ≤ m → x i = y i := by
  by_cases h : x = y
  · subst h
    simp [seqDist_self]
  · rw [seqDist, dif_neg h]
    have hpow : (1 / 2 : ℝ) ^ firstDiff x y h < (1 / 2 : ℝ) ^ m ↔ m < firstDiff x y h := by
      constructor
      · intro hlt
        by_contra hle
        push Not at hle
        have : (1 / 2 : ℝ) ^ m ≤ (1 / 2 : ℝ) ^ firstDiff x y h :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hle
        linarith
      · intro hlt
        exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) hlt
    rw [hpow]
    constructor
    · intro hlt i hi
      by_contra hne
      have hle : firstDiff x y h ≤ m := firstDiff_min h ⟨i, hi, hne⟩
      omega
    · intro hagree
      by_contra hle
      push Not at hle
      rcases firstDiff_spec h with ⟨i, hi, hne⟩
      exact hne (hagree i (le_trans hi hle))

lemma seqDist_triangle (x y z : ℤ → Bool) : seqDist x z ≤ seqDist x y + seqDist y z := by
  by_cases hxz : x = z
  · subst hxz; rw [seqDist_self]; linarith [seqDist_nonneg x y, seqDist_nonneg y x]
  · by_cases hxy : x = y
    · subst hxy; rw [seqDist_self, zero_add]
    · by_cases hyz : y = z
      · subst hyz; rw [seqDist_self, add_zero]
      · have hmin : min (firstDiff x y hxy) (firstDiff y z hyz) ≤ firstDiff x z hxz := by
          by_contra hlt
          push Not at hlt
          have h1 : firstDiff x z hxz < firstDiff x y hxy := lt_of_lt_of_le hlt (min_le_left _ _)
          have h2 : firstDiff x z hxz < firstDiff y z hyz := lt_of_lt_of_le hlt (min_le_right _ _)
          have hag1 : ∀ i : ℤ, i.natAbs ≤ firstDiff x z hxz → x i = y i := by
            rw [← seqDist_lt_pow_iff, seqDist, dif_neg hxy]
            exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h1
          have hag2 : ∀ i : ℤ, i.natAbs ≤ firstDiff x z hxz → y i = z i := by
            rw [← seqDist_lt_pow_iff, seqDist, dif_neg hyz]
            exact pow_lt_pow_right_of_lt_one₀ (by norm_num) (by norm_num) h2
          rcases firstDiff_spec hxz with ⟨i, hi, hne⟩
          exact hne ((hag1 i hi).trans (hag2 i hi))
        have hle_max : seqDist x z ≤ max (seqDist x y) (seqDist y z) := by
          rw [seqDist, dif_neg hxz, seqDist, dif_neg hxy, seqDist, dif_neg hyz]
          rcases le_total (firstDiff x y hxy) (firstDiff y z hyz) with hle | hle
          · rw [min_eq_left hle] at hmin
            exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmin) (le_max_left _ _)
          · rw [min_eq_right hle] at hmin
            exact le_trans (pow_le_pow_of_le_one (by norm_num) (by norm_num) hmin) (le_max_right _ _)
        exact le_trans hle_max (max_le (by linarith [seqDist_nonneg y z]) (by linarith [seqDist_nonneg x y]))

noncomputable instance chaconMetricSpace : MetricSpace ChaconX :=
  MetricSpace.ofDistTopology
    (fun x y => seqDist x.1 y.1)
    (fun x => seqDist_self x.1)
    (fun x y => seqDist_comm x.1 y.1)
    (fun x y z => seqDist_triangle x.1 y.1 z.1)
    (by
      intro s
      rw [isOpen_iff_mem_nhds]
      constructor
      · intro hs x hx
        have hmem : s ∈ nhds x := hs x hx
        rw [nhds_subtype_eq_comap, Filter.mem_comap] at hmem
        rcases hmem with ⟨U, hU, hUs⟩
        rw [nhds_pi, Filter.mem_pi] at hU
        rcases hU with ⟨I, hIfin, t, ht, htU⟩
        let F : Finset ℤ := hIfin.toFinset
        let m : ℕ := F.sup Int.natAbs
        refine ⟨(1 / 2 : ℝ) ^ m, by positivity, fun y hy => ?_⟩
        apply hUs
        apply htU
        intro i hi
        have hiF : i ∈ F := hIfin.mem_toFinset.mpr hi
        have him : i.natAbs ≤ m := Finset.le_sup (f := Int.natAbs) hiF
        have heq : x.1 i = y.1 i := (seqDist_lt_pow_iff x.1 y.1 m).mp hy i him
        rw [← heq]
        exact mem_of_mem_nhds (ht i)
      · intro hball x hx
        rcases hball x hx with ⟨ε, hε, hsub⟩
        rcases exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num) with ⟨m, hm⟩
        let F : Finset ℤ := Finset.Icc (-(m : ℤ)) (m : ℤ)
        let U : Set (ℤ → Bool) := ⋂ i ∈ F, (fun y : ℤ → Bool => y i) ⁻¹' {x.1 i}
        have hU_open : IsOpen U :=
          isOpen_biInter_finset fun i _ => (isOpen_discrete _).preimage (continuous_apply i)
        have hxU : x.1 ∈ U := Set.mem_iInter₂.mpr fun _ _ => rfl
        have hpre : Subtype.val ⁻¹' U ⊆ s := by
          intro y hy
          apply hsub
          refine lt_trans ((seqDist_lt_pow_iff x.1 y.1 m).mpr ?_) hm
          intro i hi
          have hiF : i ∈ F := Finset.mem_Icc.mpr ⟨by omega, by omega⟩
          exact (Set.mem_iInter₂.mp hy i hiF).symm
        exact Filter.mem_of_superset ((hU_open.preimage continuous_subtype_val).mem_nhds hxU) hpre)
    (fun x y h => Subtype.ext (eq_of_seqDist_eq_zero h))

end Ultrametric

lemma chacon_dist_lt_pow_iff (x y : ChaconX) (m : ℕ) :
    dist x y < (1 / 2 : ℝ) ^ m ↔ ∀ i : ℤ, i.natAbs ≤ m → x.1 i = y.1 i :=
  seqDist_lt_pow_iff x.1 y.1 m

/-! ### 4. Shift homeomorphism on `ChaconX` -/

/-- Left shift by `n : ℤ` on `ℤ → Bool`. -/
def shiftSeq (n : ℤ) (x : ℤ → Bool) : ℤ → Bool := fun i => x (i + n)

lemma shiftSeq_mem {n : ℤ} {x : ℤ → Bool} (hx : x ∈ chaconSet) :
    shiftSeq n x ∈ chaconSet := by
  intro a L
  have hwin : window (shiftSeq n x) a L = window x (a + n) L := by
    apply List.ext_getElem (by simp [window_length])
    intro i hi _
    have hiL : i < L := by simpa [window_length] using hi
    rw [window_getElem (shiftSeq n x) a L i hiL, window_getElem x (a + n) L i hiL]
    simp [shiftSeq, add_assoc, add_comm]
  rw [hwin]
  exact hx (a + n) L

/-- The shift homeomorphism `σ : ChaconX ≃ₜ ChaconX`. -/
def chaconShift : ChaconX ≃ₜ ChaconX where
  toFun x := ⟨shiftSeq 1 x.1, shiftSeq_mem x.2⟩
  invFun x := ⟨shiftSeq (-1) x.1, shiftSeq_mem x.2⟩
  left_inv x := Subtype.ext (funext fun i => by simp [shiftSeq])
  right_inv x := Subtype.ext (funext fun i => by simp [shiftSeq])
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    exact (continuous_apply (i + 1)).comp (continuous_subtype_val : Continuous (Subtype.val : ChaconX → ℤ → Bool))
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    refine continuous_pi fun i => ?_
    exact (continuous_apply (i + (-1))).comp (continuous_subtype_val : Continuous (Subtype.val : ChaconX → ℤ → Bool))

lemma chaconShift_iter_nat (n : ℕ) (x : ChaconX) :
    (chaconShift^[n] x).1 = shiftSeq (n : ℤ) x.1 := by
  induction n generalizing x with
  | zero => funext i; simp [shiftSeq]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    funext i
    change x.1 (i + (n : ℤ) + 1) = x.1 (i + ((n + 1 : ℕ) : ℤ))
    exact congrArg x.1 (by omega)

lemma chaconShift_symm_iter_nat (n : ℕ) (x : ChaconX) :
    (chaconShift.symm^[n] x).1 = shiftSeq (-(n : ℤ)) x.1 := by
  induction n generalizing x with
  | zero => funext i; simp [shiftSeq]
  | succ n ih =>
    rw [Function.iterate_succ_apply, ih]
    funext i
    change x.1 (i + (-(n : ℤ)) + -1) = x.1 (i + -((n + 1 : ℕ) : ℤ))
    exact congrArg x.1 (by omega)

lemma iterateZ_chaconShift (n : ℤ) (x : ChaconX) :
    (iterateZ chaconShift n x).1 = shiftSeq n x.1 := by
  cases n with
  | ofNat m =>
    exact chaconShift_iter_nat m x
  | negSucc m =>
    change (chaconShift.symm^[m + 1] x).1 = shiftSeq (Int.negSucc m) x.1
    rw [chaconShift_symm_iter_nat (m + 1) x]
    funext i
    simp only [shiftSeq]
    congr 1

/-! ### 5. Uniform recurrence, minimality, and aperiodicity -/

/-- Every window of length `2 * h_k` in any `x ∈ chaconSet` contains an exact copy of `B_k`. -/
lemma chacon_block_occurs_in_window {x : ℤ → Bool} (hx : x ∈ chaconSet) (k : ℕ) (a : ℤ) :
    ∃ q : ℕ, q ≤ chaconLen k ∧
      ∀ i (hi : i < chaconLen k), x (a + (q : ℤ) + (i : ℤ)) = (chaconBlock k)[i]'hi := by
  rcases hx a (2 * chaconLen k) with ⟨M, pos, hocc⟩
  let N := max M k
  have hMN : M ≤ N := le_max_left M k
  have hkN : k ≤ N := le_max_right M k
  have hoccN : OccursIn (window x a (2 * chaconLen k)) (chaconBlock N) pos := by
    simpa using hocc.trans (occursIn_chaconBlock_prefix hMN)
  have hpos_bound : pos + 2 * chaconLen k ≤ chaconLen N := by
    have := hoccN.1
    rw [window_length] at this
    exact this
  rcases chaconBlock_contains_block hkN pos hpos_bound with ⟨q', hqp, hqend, hBk⟩
  refine ⟨q' - pos, by omega, fun i hi => ?_⟩
  have hidx : q' - pos + i < 2 * chaconLen k := by omega
  have h1 := hoccN.2 (q' - pos + i) (by rw [window_length]; exact hidx)
  have h2 := hBk.2 i hi
  rw [window_getElem x a (2 * chaconLen k) (q' - pos + i) hidx] at h1
  have heq : pos + (q' - pos + i) = q' + i := by omega
  have heq2 : a + ((q' - pos : ℕ) : ℤ) + (i : ℤ) = a + ((q' - pos + i : ℕ) : ℤ) := by omega
  rw [heq2, ← h1]
  simpa [heq] using h2

/-- Any allowed word `w` occurring in `B_k` appears in `x ∈ chaconSet` inside every interval
`[a, a + 2 * h_k)` starting at some offset `q + pos` with `q + pos ≤ 2 * h_k`. -/
lemma chacon_word_occurs_in_window {x : ℤ → Bool} (hx : x ∈ chaconSet)
    {w : List Bool} {k pos : ℕ} (hw : OccursIn w (chaconBlock k) pos) (a : ℤ) :
    ∃ t : ℕ, t ≤ 2 * chaconLen k ∧
      ∀ i (hi : i < w.length), x (a + (t : ℤ) + (i : ℤ)) = w[i]'hi := by
  rcases chacon_block_occurs_in_window hx k a with ⟨q, hq, hBk⟩
  have hpos_le : pos ≤ chaconLen k := by have := hw.1; unfold chaconLen; omega
  refine ⟨q + pos, by omega, fun i hi => ?_⟩
  have hpi : pos + i < chaconLen k := by have := hw.1; unfold chaconLen; omega
  have heq : a + ((q + pos : ℕ) : ℤ) + (i : ℤ) = a + (q : ℤ) + ((pos + i : ℕ) : ℤ) := by omega
  rw [heq, hBk (pos + i) hpi]
  exact hw.2 i hi

/-- The Chacon subshift `(ChaconX, chaconShift)` is minimal. -/
lemma chacon_minimal : IsMinimal chaconShift := by
  intro x
  rw [Metric.dense_iff]
  intro y ε hε
  rcases exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num) with ⟨L, hL⟩
  rcases y.2 (-(L : ℤ)) (2 * L + 1) with ⟨k, pos, hw⟩
  rcases chacon_word_occurs_in_window x.2 hw (-(L : ℤ)) with ⟨t, _, ht⟩
  refine ⟨iterateZ chaconShift (t : ℤ) x, ?_, ⟨(t : ℤ), rfl⟩⟩
  rw [Metric.mem_ball]
  refine lt_trans ((chacon_dist_lt_pow_iff _ _ L).mpr ?_) hL
  intro i hi
  rw [iterateZ_chaconShift]
  simp only [shiftSeq]
  let idx : ℕ := (i + (L : ℤ)).toNat
  have hidx : idx < (window y.1 (-(L : ℤ)) (2 * L + 1)).length := by
    rw [window_length]; omega
  have h1 := ht idx hidx
  rw [window_getElem y.1 (-(L : ℤ)) (2 * L + 1) idx (by rw [window_length] at hidx; exact hidx)] at h1
  have heq1 : i + (t : ℤ) = -(L : ℤ) + (t : ℤ) + (idx : ℤ) := by omega
  have heq2 : -(L : ℤ) + (idx : ℤ) = i := by omega
  rw [heq1, h1, heq2]

/-- No sequence in `chaconSet` has a positive period `p`. -/
lemma chacon_not_periodic {x : ℤ → Bool} (hx : x ∈ chaconSet) {p : ℕ} (hp : 0 < p) :
    ∃ n : ℤ, x (n + (p : ℤ)) ≠ x n := by
  by_contra hper
  push Not at hper
  have hper_mul : ∀ (m : ℕ) (n : ℤ), x (n + ((m * p : ℕ) : ℤ)) = x n := by
    intro m
    induction m with
    | zero => intro n; simp
    | succ m ih =>
      intro n
      have heq : n + (((m + 1) * p : ℕ) : ℤ) = (n + ((m * p : ℕ) : ℤ)) + (p : ℤ) := by
        push_cast; ring
      rw [heq, hper, ih]
  let k := p
  have hk_gt : p < chaconLen k := chaconLen_ge p
  let rem := sumLen k p % p
  have hrem_lt : rem < p := Nat.mod_lt _ hp
  let t : ℕ := if rem ≤ 1 then 1 - rem else p + 1 - rem
  have ht_le : t ≤ p := by dsimp [t]; split_ifs <;> omega
  have hmod : ∃ m : ℕ, sumLen k p + t = m * p + 1 := by
    have hdiv : sumLen k p = (sumLen k p / p) * p + rem := by
      rw [mul_comm]; exact (Nat.div_add_mod _ _).symm
    dsimp [t]
    split_ifs with h1
    · refine ⟨sumLen k p / p, ?_⟩; omega
    · refine ⟨sumLen k p / p + 1, ?_⟩
      have hmul : (sumLen k p / p + 1) * p = (sumLen k p / p) * p + p := by ring
      omega
  rcases hmod with ⟨m, hm⟩
  rcases chaconBlock_sumset k p t ht_le with ⟨p₁, p₂, h1, h2, hdiff⟩
  rcases chacon_block_occurs_in_window hx (k + p) 0 with ⟨q, _, hBkr⟩
  have hstep : ∀ j : ℕ, j < p → x ((q : ℤ) + (p₁ : ℤ) + (j : ℤ)) =
      x ((q : ℤ) + (p₁ : ℤ) + (j : ℤ) + 1) := by
    intro j hj
    have hj_lt : j < chaconLen k := lt_trans hj hk_gt
    have hp1j : p₁ + j < chaconLen (k + p) := by have := h1.1; unfold chaconLen at *; omega
    have hp2j : p₂ + j < chaconLen (k + p) := by have := h2.1; unfold chaconLen at *; omega
    have hx1 : x (0 + (q : ℤ) + ((p₁ + j : ℕ) : ℤ)) = (chaconBlock k)[j]'hj_lt := by
      rw [hBkr (p₁ + j) hp1j]; exact h1.2 j hj_lt
    have hx2 : x (0 + (q : ℤ) + ((p₂ + j : ℕ) : ℤ)) = (chaconBlock k)[j]'hj_lt := by
      rw [hBkr (p₂ + j) hp2j]; exact h2.2 j hj_lt
    have hEq1 : (q : ℤ) + (p₁ : ℤ) + (j : ℤ) = 0 + (q : ℤ) + ((p₁ + j : ℕ) : ℤ) := by omega
    have hEq2 : 0 + (q : ℤ) + ((p₂ + j : ℕ) : ℤ) =
        ((q : ℤ) + (p₁ : ℤ) + (j : ℤ) + 1) + ((m * p : ℕ) : ℤ) := by omega
    calc
      x ((q : ℤ) + (p₁ : ℤ) + (j : ℤ))
          = x (0 + (q : ℤ) + ((p₁ + j : ℕ) : ℤ)) := by rw [hEq1]
      _ = (chaconBlock k)[j]'hj_lt := hx1
      _ = x (0 + (q : ℤ) + ((p₂ + j : ℕ) : ℤ)) := hx2.symm
      _ = x (((q : ℤ) + (p₁ : ℤ) + (j : ℤ) + 1) + ((m * p : ℕ) : ℤ)) := by rw [hEq2]
      _ = x ((q : ℤ) + (p₁ : ℤ) + (j : ℤ) + 1) := hper_mul m _
  have hconst_block : ∀ j : ℕ, j ≤ p →
      x ((q : ℤ) + (p₁ : ℤ) + (j : ℤ)) = x ((q : ℤ) + (p₁ : ℤ)) := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have hj_lt : j < p := by omega
      have heq : (q : ℤ) + (p₁ : ℤ) + ((j + 1 : ℕ) : ℤ) = (q : ℤ) + (p₁ : ℤ) + (j : ℤ) + 1 := by
        omega
      rw [heq, ← hstep j hj_lt, ih (by omega)]
  have hconst_all : ∀ n : ℤ, x n = x ((q : ℤ) + (p₁ : ℤ)) := by
    intro n
    set base : ℤ := (q : ℤ) + (p₁ : ℤ)
    let r : ℤ := (n - base) % (p : ℤ)
    have hr0 : 0 ≤ r := Int.emod_nonneg _ (by omega)
    have hrp : r < (p : ℤ) := Int.emod_lt_of_pos _ (by omega)
    have hdiv : n - base = (p : ℤ) * ((n - base) / (p : ℤ)) + r :=
      (Int.mul_ediv_add_emod (n - base) (p : ℤ)).symm
    have hper_int : ∀ (s : ℤ) (z : ℤ), x (z + s * (p : ℤ)) = x z := by
      intro s
      induction s using Int.induction_on with
      | zero => intro z; simp
      | succ d ih =>
        intro z
        have heq : z + ((d : ℤ) + 1) * (p : ℤ) = (z + (d : ℤ) * (p : ℤ)) + (p : ℤ) := by ring
        rw [heq, hper, ih]
      | pred d ih =>
        intro z
        have hback : ∀ w : ℤ, x (w - (p : ℤ)) = x w := by
          intro w
          have := hper (w - (p : ℤ))
          simpa using this.symm
        have heq : z + (-(d : ℤ) - 1) * (p : ℤ) = (z + (-(d : ℤ)) * (p : ℤ)) - (p : ℤ) := by ring
        rw [heq, hback, ih]
    have hn_eq : n = (base + r) + ((n - base) / (p : ℤ)) * (p : ℤ) := by linarith
    rw [hn_eq, hper_int]
    have hreq : base + r = base + (r.toNat : ℤ) := by omega
    rw [hreq]
    exact hconst_block r.toNat (by omega)
  -- Yet `B₁ = [false, false, true, false]` occurs in `x`, contradicting constancy.
  rcases chacon_block_occurs_in_window hx 1 0 with ⟨q₁, _, hB1⟩
  have hfalse : x (0 + (q₁ : ℤ) + (0 : ℤ)) = false := by
    simpa [chaconBlock] using hB1 0 (by decide)
  have htrue : x (0 + (q₁ : ℤ) + (2 : ℤ)) = true := by
    simpa [chaconBlock] using hB1 2 (by decide)
  have hcontra : false = true := by
    rw [← hfalse, ← htrue, hconst_all (0 + (q₁ : ℤ) + (0 : ℤ)),
      hconst_all (0 + (q₁ : ℤ) + (2 : ℤ))]
  exact Bool.false_ne_true hcontra

/-! ### 6. Baire category proof that no point of `ChaconX` is distal -/

/-- Open set of points `y ≠ x` that get within `(1/2)^m` of `x` along some shift iterate. -/
def proxOpen (x : ChaconX) (m : ℕ) : Set ChaconX :=
  {y : ChaconX | y ≠ x ∧ ∃ n : ℤ, dist (iterateZ chaconShift n x) (iterateZ chaconShift n y) < (1 / 2 : ℝ) ^ m}

lemma continuous_iterateZ_chaconShift (n : ℤ) :
    Continuous (iterateZ chaconShift n) := by
  cases n with
  | ofNat m => exact chaconShift.continuous.iterate m
  | negSucc m => exact chaconShift.symm.continuous.iterate (m + 1)

lemma isOpen_proxOpen (x : ChaconX) (m : ℕ) : IsOpen (proxOpen x m) := by
  have heq : proxOpen x m = ({x}ᶜ) ∩ ⋃ n : ℤ,
      {y : ChaconX | dist (iterateZ chaconShift n x) (iterateZ chaconShift n y) < (1 / 2 : ℝ) ^ m} := by
    ext y; simp [proxOpen]
  rw [heq]
  refine isOpen_compl_singleton.inter (isOpen_iUnion fun n => ?_)
  exact isOpen_lt (continuous_const.dist (continuous_iterateZ_chaconShift n)) continuous_const

lemma dense_proxOpen (x : ChaconX) (m : ℕ) : Dense (proxOpen x m) := by
  rw [Metric.dense_iff]
  intro z ε hε
  rcases exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num) with ⟨L, hL⟩
  rcases z.2 (-(L : ℤ)) (2 * L + 1) with ⟨k₀, pos, hw⟩
  let r : ℕ := 2 * chaconLen k₀
  have hr_pos : 0 < r := by have := chaconLen_pos k₀; omega
  let k : ℕ := 2 * m + 1
  have hk_gt : 2 * m + 1 < chaconLen k := by
    have := chaconLen_ge k; omega
  let D₀ : ℕ := sumLen k r
  have hD₀_pos : 0 < D₀ := sumLen_pos hr_pos
  rcases chacon_word_occurs_in_window x.2 hw ((D₀ : ℤ) - (L : ℤ)) with ⟨t, ht_le, ht⟩
  let d : ℕ := D₀ + t
  have hd_pos : 0 < d := by omega
  let y : ChaconX := iterateZ chaconShift (d : ℤ) x
  refine ⟨y, ?_, ?_⟩
  · -- `y ∈ Metric.ball z ε`
    rw [Metric.mem_ball]
    refine lt_trans ((chacon_dist_lt_pow_iff y z L).mpr ?_) hL
    intro i hi
    rw [iterateZ_chaconShift]
    simp only [shiftSeq]
    let idx : ℕ := (i + (L : ℤ)).toNat
    have hidx : idx < (window z.1 (-(L : ℤ)) (2 * L + 1)).length := by
      rw [window_length]; omega
    have h1 := ht idx hidx
    rw [window_getElem z.1 (-(L : ℤ)) (2 * L + 1) idx (by rw [window_length] at hidx; exact hidx)] at h1
    have heq1 : i + (d : ℤ) = ((D₀ : ℤ) - (L : ℤ)) + (t : ℤ) + (idx : ℤ) := by omega
    have heq2 : -(L : ℤ) + (idx : ℤ) = i := by omega
    rw [heq1, h1, heq2]
  · -- `y ∈ proxOpen x m`
    refine ⟨?_, ?_⟩
    · -- `y ≠ x` by aperiodicity of `x`
      intro hyx
      rcases chacon_not_periodic x.2 hd_pos with ⟨n, hn⟩
      have hsame : y.1 n = x.1 n := congrArg (fun u : ChaconX => u.1 n) hyx
      rw [iterateZ_chaconShift] at hsame
      exact hn hsame
    · -- `∃ n, dist (σ^n x) (σ^n y) < (1/2)^m` via the Sumset Lemma
      rcases chaconBlock_sumset k r t ht_le with ⟨p₁, p₂, h1, h2, hdiff⟩
      rcases chacon_block_occurs_in_window x.2 (k + r) 0 with ⟨q, _, hBkr⟩
      let n : ℤ := (q : ℤ) + (p₁ : ℤ) + (m : ℤ)
      refine ⟨n, (chacon_dist_lt_pow_iff _ _ m).mpr ?_⟩
      intro i hi
      rw [iterateZ_chaconShift, iterateZ_chaconShift, iterateZ_chaconShift]
      simp only [shiftSeq]
      let j : ℕ := (i + (m : ℤ)).toNat
      have hj_lt : j < chaconLen k := by omega
      have hp1j : p₁ + j < chaconLen (k + r) := by have := h1.1; unfold chaconLen at *; omega
      have hp2j : p₂ + j < chaconLen (k + r) := by have := h2.1; unfold chaconLen at *; omega
      have hx1 : x.1 (0 + (q : ℤ) + ((p₁ + j : ℕ) : ℤ)) = (chaconBlock k)[j]'hj_lt := by
        rw [hBkr (p₁ + j) hp1j]; exact h1.2 j hj_lt
      have hx2 : x.1 (0 + (q : ℤ) + ((p₂ + j : ℕ) : ℤ)) = (chaconBlock k)[j]'hj_lt := by
        rw [hBkr (p₂ + j) hp2j]; exact h2.2 j hj_lt
      have hEq1 : i + n = 0 + (q : ℤ) + ((p₁ + j : ℕ) : ℤ) := by omega
      have hEq2 : i + n + (d : ℤ) = 0 + (q : ℤ) + ((p₂ + j : ℕ) : ℤ) := by omega
      rw [hEq2, hEq1, hx1, hx2]

/-- No point in `ChaconX` is distal under `chaconShift`. -/
lemma chacon_not_distal (x : ChaconX) : ¬ IsDistalPoint chaconShift x := by
  intro hdist
  have hdense : Dense (⋂ m : ℕ, proxOpen x m) :=
    dense_iInter_of_isOpen_nat (isOpen_proxOpen x) (dense_proxOpen x)
  rcases hdense.nonempty with ⟨y, hy⟩
  have hmem : ∀ m : ℕ, y ∈ proxOpen x m := Set.mem_iInter.mp hy
  have hne : y ≠ x := (hmem 0).1
  have hprox : IsProximal chaconShift x y := by
    unfold IsProximal
    apply le_antisymm
    · apply le_of_forall_pos_le_add
      intro ε hε
      rw [zero_add]
      rcases exists_pow_lt_of_lt_one hε (show (1 / 2 : ℝ) < 1 by norm_num) with ⟨m, hm⟩
      rcases (hmem m).2 with ⟨n, hn⟩
      have hbdd : BddBelow (Set.range fun n : ℤ =>
          dist (iterateZ chaconShift n x) (iterateZ chaconShift n y)) :=
        ⟨0, by rintro _ ⟨k, rfl⟩; exact dist_nonneg⟩
      exact le_of_lt (lt_trans (lt_of_le_of_lt (ciInf_le hbdd n) hn) hm)
    · exact Real.iInf_nonneg fun _ => dist_nonneg
  exact hne (hdist y hprox)

lemma chacon_not_pointDistal : ¬ IsPointDistal chaconShift := by
  rintro ⟨x, hdist, _⟩
  exact chacon_not_distal x hdist

end OMA.S_mo_161249.Proof

open OMA.S_mo_161249 OMA.S_mo_161249.Proof in
theorem OMA.solution : type_of% @OMA.S_mo_161249.main :=
  ⟨ChaconX, chaconMetricSpace, inferInstance, inferInstance, inferInstance, chaconShift,
    chacon_minimal, chacon_not_pointDistal⟩
