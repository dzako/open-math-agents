-- Credit: @longvvy
import OMAReductions.R_oeis_a000009_R1

/-!
# Proof of `oeis-a000009.R1.H1`

Proves the strict partition growth bound: for all `k, n : ℕ` with `6 * k + 9 ≤ n`,
`q(n) + k ≤ q(n + 1)`, where `q(n) = (Nat.Partition.distincts n).card` (OEIS A000009).

Proof via an explicit combinatorial injection:
1. Map each strict partition `p` of `n` (`n > 0`) to a strict partition `bump p` of `n + 1`
   by incrementing its largest part `M` to `M + 1`. This map is injective on strict partitions,
   and every partition in its image lacks `maxPart - 1` among its parts.
2. For each `j ∈ Fin k`, construct the 3-part strict partition `{m, m - 1, r}` of `n + 1`,
   where `r = 2 * j + 1` (if `n` is odd) or `2 * j + 2` (if `n` is even) and
   `m = (n + 2 - r) / 2`. Since `6 * k + 9 ≤ n`, we have `0 < r < m - 1 < m`, so these `k`
   partitions are pairwise distinct (distinguished by their minimum part `r`) and every one of
   them contains both its maximum part `m` and `m - 1`, hence is disjoint from the image of `bump`.
-/

namespace OMA.P_oeis_a000009_R1_H1

open OMA.S_oeis_a000009

/-- The largest part of a partition of a positive integer `n`. -/
private noncomputable def maxPart {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) : ℕ :=
  have hne : p.parts.toFinset.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have hp0 : p.parts = 0 := by
      by_contra hne0
      obtain ⟨x, hx⟩ := Multiset.exists_mem_of_ne_zero hne0
      have hx' : x ∈ p.parts.toFinset := Multiset.mem_toFinset.mpr hx
      rw [h] at hx'
      exact Finset.notMem_empty x hx'
    have hsum := p.parts_sum
    rw [hp0, Multiset.sum_zero] at hsum
    omega
  p.parts.toFinset.max' hne

private lemma maxPart_mem {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) :
    maxPart hn p ∈ p.parts := by
  unfold maxPart
  exact Multiset.mem_toFinset.mp (Finset.max'_mem _ _)

private lemma le_maxPart {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) {x : ℕ} (hx : x ∈ p.parts) :
    x ≤ maxPart hn p := by
  unfold maxPart
  exact Finset.le_max' _ x (Multiset.mem_toFinset.mpr hx)

/-- Increment the largest part of a partition `p` of `n > 0` by `1` to get a partition of `n + 1`. -/
private noncomputable def bump {n : ℕ} (hn : 0 < n) (p : Nat.Partition n) : Nat.Partition (n + 1) where
  parts := (maxPart hn p + 1) ::ₘ p.parts.erase (maxPart hn p)
  parts_pos := by
    intro i hi
    rcases Multiset.mem_cons.mp hi with rfl | hi'
    · omega
    · exact p.parts_pos (Multiset.mem_of_mem_erase hi')
  parts_sum := by
    rw [Multiset.sum_cons]
    have hcons : maxPart hn p ::ₘ p.parts.erase (maxPart hn p) = p.parts :=
      Multiset.cons_erase (maxPart_mem hn p)
    have hsum : maxPart hn p + (p.parts.erase (maxPart hn p)).sum = n := by
      rw [← Multiset.sum_cons, hcons, p.parts_sum]
    omega

private lemma lt_maxPart_of_mem_erase {n : ℕ} (hn : 0 < n) {p : Nat.Partition n}
    (hp : p.parts.Nodup) {x : ℕ} (hx : x ∈ p.parts.erase (maxPart hn p)) :
    x < maxPart hn p := by
  have hmem : x ∈ p.parts := Multiset.mem_of_mem_erase hx
  have hle : x ≤ maxPart hn p := le_maxPart hn p hmem
  have hne : x ≠ maxPart hn p := by
    intro heq
    subst heq
    exact (Multiset.Nodup.notMem_erase hp) hx
  omega

private lemma mem_distincts_iff {n : ℕ} {p : Nat.Partition n} :
    p ∈ Nat.Partition.distincts n ↔ p.parts.Nodup := by
  simp [Nat.Partition.distincts]

private lemma bump_mem_distincts {n : ℕ} (hn : 0 < n) {p : Nat.Partition n}
    (hp : p ∈ Nat.Partition.distincts n) :
    bump hn p ∈ Nat.Partition.distincts (n + 1) := by
  rw [mem_distincts_iff] at hp ⊢
  rw [bump, Multiset.nodup_cons]
  refine ⟨?_, hp.erase _⟩
  intro hmem
  have hlt := lt_maxPart_of_mem_erase hn hp hmem
  omega

private lemma maxPart_bump {n : ℕ} (hn : 0 < n) {p : Nat.Partition n}
    (hp : p.parts.Nodup) :
    maxPart (Nat.succ_pos n) (bump hn p) = maxPart hn p + 1 := by
  apply le_antisymm
  · have hmem := maxPart_mem (Nat.succ_pos n) (bump hn p)
    rcases Multiset.mem_cons.mp hmem with h | h
    · omega
    · have hlt := lt_maxPart_of_mem_erase hn hp h
      omega
  · exact le_maxPart (Nat.succ_pos n) (bump hn p) (Multiset.mem_cons_self _ _)

private lemma bump_injOn {n : ℕ} (hn : 0 < n) :
    Set.InjOn (bump hn) (Nat.Partition.distincts n : Set (Nat.Partition n)) := by
  intro p₁ hp₁ p₂ hp₂ heq
  have hnd₁ : p₁.parts.Nodup := mem_distincts_iff.mp hp₁
  have hnd₂ : p₂.parts.Nodup := mem_distincts_iff.mp hp₂
  have hmax : maxPart hn p₁ = maxPart hn p₂ := by
    have h1 := maxPart_bump hn hnd₁
    have h2 := maxPart_bump hn hnd₂
    rw [heq] at h1
    omega
  have hparts : (bump hn p₁).parts = (bump hn p₂).parts := congrArg Nat.Partition.parts heq
  simp only [bump, hmax] at hparts
  have herase : p₁.parts.erase (maxPart hn p₂) = p₂.parts.erase (maxPart hn p₂) :=
    Multiset.cons_inj_right (maxPart hn p₂ + 1) |>.mp hparts
  apply Nat.Partition.ext
  calc
    p₁.parts = maxPart hn p₁ ::ₘ p₁.parts.erase (maxPart hn p₁) :=
      (Multiset.cons_erase (maxPart_mem hn p₁)).symm
    _ = maxPart hn p₂ ::ₘ p₁.parts.erase (maxPart hn p₂) := by rw [hmax]
    _ = maxPart hn p₂ ::ₘ p₂.parts.erase (maxPart hn p₂) := by rw [herase]
    _ = p₂.parts := Multiset.cons_erase (maxPart_mem hn p₂)

private lemma bump_pred_max_notMem {n : ℕ} (hn : 0 < n) {p : Nat.Partition n}
    (hp : p.parts.Nodup) :
    maxPart (Nat.succ_pos n) (bump hn p) - 1 ∉ (bump hn p).parts := by
  rw [maxPart_bump hn hp]
  simp only [Nat.add_sub_cancel, bump, Multiset.mem_cons, not_or]
  refine ⟨by omega, ?_⟩
  exact Multiset.Nodup.notMem_erase hp

/-- The smallest part of the `j`-th extra 3-part strict partition of `n + 1`. -/
private def extraR (n j : ℕ) : ℕ :=
  if n % 2 = 1 then 2 * j + 1 else 2 * j + 2

/-- The largest part of the `j`-th extra 3-part strict partition of `n + 1`. -/
private def extraM (n j : ℕ) : ℕ :=
  (n + 2 - extraR n j) / 2

private lemma extra_arith {k n : ℕ} (hkn : 6 * k + 9 ≤ n) {j : ℕ} (hj : j < k) :
    0 < extraR n j ∧ extraR n j < extraM n j - 1 ∧
      extraM n j + (extraM n j - 1) + extraR n j = n + 1 := by
  unfold extraM extraR
  split_ifs <;> omega

/-- Explicit 3-part strict partition `{m, m - 1, r}` of `n + 1` with consecutive top parts. -/
private def extraPart {k n : ℕ} (hkn : 6 * k + 9 ≤ n) (j : Fin k) : Nat.Partition (n + 1) where
  parts := extraM n j.val ::ₘ (extraM n j.val - 1) ::ₘ extraR n j.val ::ₘ 0
  parts_pos := by
    have ⟨hr0, hrm, _⟩ := extra_arith hkn j.isLt
    intro i hi
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hi
    rcases hi with rfl | rfl | rfl <;> omega
  parts_sum := by
    have ⟨_, _, hsum⟩ := extra_arith hkn j.isLt
    simp only [Multiset.sum_cons, Multiset.sum_zero, add_zero]
    omega

private lemma extraPart_mem_distincts {k n : ℕ} (hkn : 6 * k + 9 ≤ n) (j : Fin k) :
    extraPart hkn j ∈ Nat.Partition.distincts (n + 1) := by
  have ⟨hr0, hrm, _⟩ := extra_arith hkn j.isLt
  rw [mem_distincts_iff]
  simp only [extraPart, Multiset.nodup_cons, Multiset.mem_cons, Multiset.notMem_zero,
    or_false, not_false_eq_true, Multiset.nodup_zero, and_true, not_or]
  exact ⟨⟨by omega, by omega⟩, by omega⟩

private lemma maxPart_extraPart {k n : ℕ} (hkn : 6 * k + 9 ≤ n) (j : Fin k) :
    maxPart (Nat.succ_pos n) (extraPart hkn j) = extraM n j.val := by
  have ⟨hr0, hrm, _⟩ := extra_arith hkn j.isLt
  apply le_antisymm
  · have hmem : maxPart (Nat.succ_pos n) (extraPart hkn j) ∈
        extraM n j.val ::ₘ (extraM n j.val - 1) ::ₘ extraR n j.val ::ₘ 0 :=
      maxPart_mem (Nat.succ_pos n) (extraPart hkn j)
    simp only [Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem
    rcases hmem with h | h | h <;> omega
  · have hmem : extraM n j.val ∈ (extraPart hkn j).parts := by simp [extraPart]
    exact le_maxPart (Nat.succ_pos n) (extraPart hkn j) hmem

private lemma extraPart_ne_bump {k n : ℕ} (hkn : 6 * k + 9 ≤ n) (j : Fin k)
    {p : Nat.Partition n} (hp : p ∈ Nat.Partition.distincts n) :
    extraPart hkn j ≠ bump (by omega : 0 < n) p := by
  intro heq
  have hnd : p.parts.Nodup := mem_distincts_iff.mp hp
  have hnot := bump_pred_max_notMem (by omega : 0 < n) hnd
  rw [← heq, maxPart_extraPart hkn j] at hnot
  apply hnot
  simp [extraPart]

private lemma extraPart_inj {k n : ℕ} (hkn : 6 * k + 9 ≤ n) :
    Function.Injective (extraPart hkn) := by
  intro j₁ j₂ heq
  have h₁ := extra_arith hkn j₁.isLt
  have h₂ := extra_arith hkn j₂.isLt
  have hparts : (extraPart hkn j₁).parts = (extraPart hkn j₂).parts :=
    congrArg Nat.Partition.parts heq
  have hmem₁ : extraR n j₁.val ∈ (extraPart hkn j₂).parts := by
    rw [← hparts]; simp [extraPart]
  have hmem₂ : extraR n j₂.val ∈ (extraPart hkn j₁).parts := by
    rw [hparts]; simp [extraPart]
  simp only [extraPart, Multiset.mem_cons, Multiset.notMem_zero, or_false] at hmem₁ hmem₂
  have hreq : extraR n j₁.val = extraR n j₂.val := by
    rcases hmem₁ with h | h | h <;> rcases hmem₂ with h' | h' | h' <;> omega
  unfold extraR at hreq
  apply Fin.ext
  split_ifs at hreq <;> omega

end OMA.P_oeis_a000009_R1_H1

theorem OMA.solution : OMA.R_oeis_a000009_R1.H1 := by
  classical
  intro k n hkn
  have hn : 0 < n := by omega
  let S₁ : Finset (Nat.Partition (n + 1)) :=
    (Nat.Partition.distincts n).image (OMA.P_oeis_a000009_R1_H1.bump hn)
  let S₂ : Finset (Nat.Partition (n + 1)) :=
    Finset.univ.image (OMA.P_oeis_a000009_R1_H1.extraPart hkn)
  have hS₁_sub : S₁ ⊆ Nat.Partition.distincts (n + 1) := by
    intro q hq
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq
    exact OMA.P_oeis_a000009_R1_H1.bump_mem_distincts hn hp
  have hS₂_sub : S₂ ⊆ Nat.Partition.distincts (n + 1) := by
    intro q hq
    obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hq
    exact OMA.P_oeis_a000009_R1_H1.extraPart_mem_distincts hkn j
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_left]
    intro q hq₁ hq₂
    obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hq₁
    obtain ⟨j, _, heq⟩ := Finset.mem_image.mp hq₂
    exact OMA.P_oeis_a000009_R1_H1.extraPart_ne_bump hkn j hp heq
  have hcard₁ : S₁.card = (Nat.Partition.distincts n).card :=
    Finset.card_image_of_injOn (OMA.P_oeis_a000009_R1_H1.bump_injOn hn)
  have hcard₂ : S₂.card = k := by
    rw [Finset.card_image_of_injective _ (OMA.P_oeis_a000009_R1_H1.extraPart_inj hkn),
      Finset.card_univ, Fintype.card_fin]
  unfold OMA.S_oeis_a000009.strictPartitionCount
  calc
    (Nat.Partition.distincts n).card + k = S₁.card + S₂.card := by rw [hcard₁, hcard₂]
    _ = (S₁ ∪ S₂).card := (Finset.card_union_of_disjoint hdisj).symm
    _ ≤ (Nat.Partition.distincts (n + 1)).card :=
      Finset.card_le_card (Finset.union_subset hS₁_sub hS₂_sub)
