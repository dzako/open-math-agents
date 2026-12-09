import OMAStatements.S_mo_263701

/-!
Collapse of the finite-variable hierarchy for Δ₀-definable sets of natural numbers:
using the polynomial pairing function (a + b)^2 + a, any bounded-quantifier formula
with variables below N is translated into an equivalent Δ₀ formula using at most 6 variables.
-/

namespace Mo263701Proof

open OMA.S_mo_263701

private def pair (a b : ℕ) : ℕ := (a + b) * (a + b) + a

private def tmPair (s t : Tm) : Tm := .add (.mul (.add s t) (.add s t)) s

private lemma tmPair_eval (s t : Tm) (v : ℕ → ℕ) :
    (tmPair s t).eval v = pair (s.eval v) (t.eval v) := rfl

private lemma tmPair_vars (s t : Tm) :
    (tmPair s t).vars = s.vars ∪ t.vars := by
  ext i
  simp [tmPair, Tm.vars]
  tauto

private lemma le_pair_left (a b : ℕ) : a ≤ pair a b :=
  Nat.le_add_left _ _

private lemma le_pair_right (a b : ℕ) : b ≤ pair a b := by
  rcases b with _ | b
  · simp [pair]
  · unfold pair
    nlinarith

private lemma pair_mono {a₁ a₂ b₁ b₂ : ℕ} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    pair a₁ b₁ ≤ pair a₂ b₂ := by
  unfold pair
  nlinarith

private lemma pair_inj {a₁ b₁ a₂ b₂ : ℕ} (h : pair a₁ b₁ = pair a₂ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  unfold pair at h
  have hs : a₁ + b₁ = a₂ + b₂ := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · have h1 : a₁ + b₁ + 1 ≤ a₂ + b₂ := hlt
      nlinarith
    · have h1 : a₂ + b₂ + 1 ≤ a₁ + b₁ := hlt
      nlinarith
  rw [hs] at h
  omega

private def encode : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n + 1, v => pair (v 0) (encode n (fun i => v (i + 1)))

private def termBound : Tm → Tm
  | .var _ => .var 0
  | .zero => .zero
  | .one => .one
  | .add s t => .add (termBound s) (termBound t)
  | .mul s t => .mul (termBound s) (termBound t)

private def codeBound : ℕ → Tm → Tm
  | 0, _ => .zero
  | n + 1, b => tmPair b (codeBound n b)

private def zeroCode : ℕ → Tm
  | 0 => .zero
  | n + 1 => tmPair .zero (zeroCode n)

private lemma le_encode {N i : ℕ} (hi : i < N) (v : ℕ → ℕ) : v i ≤ encode N v := by
  induction N generalizing i v with
  | zero => exact absurd hi (Nat.not_lt_zero _)
  | succ n ih =>
    rcases i with _ | i
    · exact le_pair_left _ _
    · exact le_trans (ih (Nat.succ_lt_succ_iff.mp hi) (fun k => v (k + 1))) (le_pair_right _ _)

private lemma termBound_vars (t : Tm) : (termBound t).vars ⊆ {0} := by
  induction t with
  | var _ => simp [termBound, Tm.vars]
  | zero => simp [termBound, Tm.vars]
  | one => simp [termBound, Tm.vars]
  | add s t ihs iht =>
    simp only [termBound, Tm.vars]
    exact Finset.union_subset ihs iht
  | mul s t ihs iht =>
    simp only [termBound, Tm.vars]
    exact Finset.union_subset ihs iht

private lemma eval_le_termBound {N : ℕ} {t : Tm} (ht : ∀ i ∈ t.vars, i < N)
    (v env : ℕ → ℕ) (h0 : env 0 = encode N v) :
    t.eval v ≤ (termBound t).eval env := by
  induction t with
  | var i =>
    simp only [Tm.eval, termBound]
    rw [h0]
    exact le_encode (ht i (by simp [Tm.vars])) v
  | zero => simp [Tm.eval, termBound]
  | one => simp [Tm.eval, termBound]
  | add s t ihs iht =>
    simp only [Tm.eval, termBound]
    exact Nat.add_le_add
      (ihs fun i hi => ht i (Finset.mem_union_left _ hi))
      (iht fun i hi => ht i (Finset.mem_union_right _ hi))
  | mul s t ihs iht =>
    simp only [Tm.eval, termBound]
    exact Nat.mul_le_mul
      (ihs fun i hi => ht i (Finset.mem_union_left _ hi))
      (iht fun i hi => ht i (Finset.mem_union_right _ hi))

private lemma codeBound_vars (N : ℕ) (b : Tm) : (codeBound N b).vars ⊆ b.vars := by
  induction N with
  | zero => simp [codeBound, Tm.vars]
  | succ n ih =>
    simp only [codeBound, tmPair_vars]
    exact Finset.union_subset Finset.Subset.rfl ih

private lemma encode_le_codeBound {N : ℕ} {v : ℕ → ℕ} {b : Tm} {env : ℕ → ℕ}
    (h : ∀ i < N, v i ≤ b.eval env) :
    encode N v ≤ (codeBound N b).eval env := by
  induction N generalizing v with
  | zero => simp [encode, codeBound, Tm.eval]
  | succ n ih =>
    simp only [encode, codeBound, tmPair_eval]
    refine pair_mono (h 0 (Nat.zero_lt_succ n)) ?_
    exact ih fun i hi => h (i + 1) (Nat.succ_lt_succ hi)

private lemma zeroCode_vars (n : ℕ) : (zeroCode n).vars = ∅ := by
  induction n with
  | zero => simp [zeroCode, Tm.vars]
  | succ n ih => simp [zeroCode, tmPair_vars, Tm.vars, ih]

private lemma zeroCode_eval (n : ℕ) (v : ℕ → ℕ) :
    (zeroCode n).eval v = encode n (fun _ => 0) := by
  induction n with
  | zero => simp [zeroCode, encode, Tm.eval]
  | succ n ih => simp [zeroCode, encode, tmPair_eval, Tm.eval, ih]

private lemma encode_update_zero {n : ℕ} (v : ℕ → ℕ) (m : ℕ) :
    encode (n + 1) (Function.update v 0 m) = pair m (encode n (fun i => v (i + 1))) := by
  simp only [encode, Function.update_self]
  exact congrArg (pair m) (congrArg (encode n) (funext fun i =>
    Function.update_of_ne (Nat.succ_ne_zero i) m v))

private lemma encode_update_succ {n i : ℕ} (v : ℕ → ℕ) (m : ℕ) :
    encode (n + 1) (Function.update v (i + 1) m) =
      pair (v 0) (encode n (Function.update (fun k => v (k + 1)) i m)) := by
  simp only [encode]
  rw [Function.update_of_ne (Ne.symm (Nat.succ_ne_zero i))]
  congr 2
  funext k
  by_cases hk : k = i
  · subst hk; simp [Function.update]
  · simp [Function.update, hk]

private def getVar : ℕ → Fm
  | 0 => .bex 2 (.var 0) (.eq (tmPair (.var 1) (.var 2)) (.var 0))
  | i + 1 =>
    .bex 2 (.var 0)
      (.bex 3 (.var 0)
        (.and (.eq (tmPair (.var 2) (.var 3)) (.var 0))
          (.bex 0 (.var 3) (.and (.eq (.var 0) (.var 3)) (getVar i)))))

private lemma getVar_proper (i : ℕ) : (getVar i).Proper := by
  induction i with
  | zero => simp [getVar, Fm.Proper, Tm.vars]
  | succ i ih => simp [getVar, Fm.Proper, Tm.vars, ih]

private lemma getVar_vars (i : ℕ) : (getVar i).vars ⊆ {0, 1, 2, 3} := by
  induction i with
  | zero =>
    simp [getVar, Fm.vars, tmPair_vars, Tm.vars, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
  | succ i ih =>
    simp [getVar, Fm.vars, tmPair_vars, Tm.vars, Finset.insert_subset_iff, ih]

private lemma getVar_holds {N i : ℕ} (hi : i < N) (v env : ℕ → ℕ)
    (h0 : env 0 = encode N v) :
    (getVar i).Holds env ↔ env 1 = v i := by
  induction i generalizing N v env with
  | zero =>
    rcases N with _ | n
    · exact absurd hi (Nat.not_lt_zero _)
    · simp only [getVar, Fm.Holds, Tm.eval, tmPair_eval, Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
        Function.update_self, Function.update_of_ne (by decide : (0 : ℕ) ≠ 2), h0, encode]
      constructor
      · rintro ⟨c, _, hc⟩
        exact (pair_inj hc).1
      · intro heq
        refine ⟨encode n (fun k => v (k + 1)), le_pair_right _ _, ?_⟩
        rw [heq]
  | succ i ih =>
    rcases N with _ | n
    · exact absurd hi (Nat.not_lt_zero _)
    · simp only [getVar, Fm.Holds, Tm.eval, tmPair_eval,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 3),
        Function.update_self, h0, encode]
      constructor
      · rintro ⟨a, _, b, _, hab, c, hc, hcb, hget⟩
        simp [Function.update] at hcb
        subst c
        have hpair := pair_inj hab
        have hsub : (Function.update (Function.update (Function.update env 2 a) 3 b) 0 b) 0 =
            encode n (fun k => v (k + 1)) := by
          simp [← hpair.2]
        have h1 : (Function.update (Function.update (Function.update env 2 a) 3 b) 0 b) 1 =
            env 1 := by
          simp [Function.update]
        rw [ih (Nat.succ_lt_succ_iff.mp hi) (fun k => v (k + 1)) _ hsub, h1] at hget
        exact hget
      · intro heq
        refine ⟨v 0, le_pair_left _ _, encode n (fun k => v (k + 1)), le_pair_right _ _, rfl,
          encode n (fun k => v (k + 1)), le_rfl, rfl, ?_⟩
        have hsub : (Function.update
            (Function.update (Function.update env 2 (v 0)) 3 (encode n (fun k => v (k + 1))))
            0 (encode n (fun k => v (k + 1)))) 0 = encode n (fun k => v (k + 1)) := by
          simp
        rw [ih (Nat.succ_lt_succ_iff.mp hi) (fun k => v (k + 1)) _ hsub]
        simpa [Function.update] using heq

private def evalEq : Tm → Fm
  | .var i => getVar i
  | .zero => .eq (.var 1) .zero
  | .one => .eq (.var 1) .one
  | .add s₁ s₂ =>
    .bex 2 (termBound s₁)
      (.and
        (.bex 3 (termBound s₂)
          (.and (.eq (.add (.var 2) (.var 3)) (.var 1))
            (.bex 1 (.var 3) (.and (.eq (.var 1) (.var 3)) (evalEq s₂)))))
        (.bex 1 (.var 2) (.and (.eq (.var 1) (.var 2)) (evalEq s₁))))
  | .mul s₁ s₂ =>
    .bex 2 (termBound s₁)
      (.and
        (.bex 3 (termBound s₂)
          (.and (.eq (.mul (.var 2) (.var 3)) (.var 1))
            (.bex 1 (.var 3) (.and (.eq (.var 1) (.var 3)) (evalEq s₂)))))
        (.bex 1 (.var 2) (.and (.eq (.var 1) (.var 2)) (evalEq s₁))))

private lemma evalEq_proper (t : Tm) : (evalEq t).Proper := by
  induction t with
  | var i => exact getVar_proper i
  | zero => simp [evalEq, Fm.Proper]
  | one => simp [evalEq, Fm.Proper]
  | add s₁ s₂ ih₁ ih₂ =>
    have h2 : 2 ∉ (termBound s₁).vars := fun h => by
      have := termBound_vars s₁ h
      simp at this
    have h3 : 3 ∉ (termBound s₂).vars := fun h => by
      have := termBound_vars s₂ h
      simp at this
    simp [evalEq, Fm.Proper, Tm.vars, h2, h3, ih₁, ih₂]
  | mul s₁ s₂ ih₁ ih₂ =>
    have h2 : 2 ∉ (termBound s₁).vars := fun h => by
      have := termBound_vars s₁ h
      simp at this
    have h3 : 3 ∉ (termBound s₂).vars := fun h => by
      have := termBound_vars s₂ h
      simp at this
    simp [evalEq, Fm.Proper, Tm.vars, h2, h3, ih₁, ih₂]

private lemma evalEq_vars (t : Tm) : (evalEq t).vars ⊆ {0, 1, 2, 3} := by
  induction t with
  | var i => exact getVar_vars i
  | zero => simp [evalEq, Fm.vars, Tm.vars]
  | one => simp [evalEq, Fm.vars, Tm.vars]
  | add s₁ s₂ ih₁ ih₂ =>
    have hs₁ : (termBound s₁).vars ⊆ {0, 1, 2, 3} :=
      Finset.Subset.trans (termBound_vars s₁) (by decide)
    have hs₂ : (termBound s₂).vars ⊆ {0, 1, 2, 3} :=
      Finset.Subset.trans (termBound_vars s₂) (by decide)
    simp [evalEq, Fm.vars, Tm.vars, Finset.insert_subset_iff,
      Finset.union_subset_iff, hs₁, hs₂, ih₁, ih₂]
  | mul s₁ s₂ ih₁ ih₂ =>
    have hs₁ : (termBound s₁).vars ⊆ {0, 1, 2, 3} :=
      Finset.Subset.trans (termBound_vars s₁) (by decide)
    have hs₂ : (termBound s₂).vars ⊆ {0, 1, 2, 3} :=
      Finset.Subset.trans (termBound_vars s₂) (by decide)
    simp [evalEq, Fm.vars, Tm.vars, Finset.insert_subset_iff,
      Finset.union_subset_iff, hs₁, hs₂, ih₁, ih₂]

private lemma evalEq_holds {N : ℕ} {t : Tm} (ht : ∀ i ∈ t.vars, i < N)
    (v env : ℕ → ℕ) (h0 : env 0 = encode N v) :
    (evalEq t).Holds env ↔ env 1 = t.eval v := by
  induction t generalizing env with
  | var i => exact getVar_holds (ht i (by simp [Tm.vars])) v env h0
  | zero => simp [evalEq, Fm.Holds, Tm.eval]
  | one => simp [evalEq, Fm.Holds, Tm.eval]
  | add s₁ s₂ ih₁ ih₂ =>
    have hs₁ : ∀ i ∈ s₁.vars, i < N := fun i hi => ht i (Finset.mem_union_left _ hi)
    have hs₂ : ∀ i ∈ s₂.vars, i < N := fun i hi => ht i (Finset.mem_union_right _ hi)
    simp only [evalEq, Fm.Holds, Tm.eval,
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 3),
      Function.update_self]
    constructor
    · rintro ⟨y₁, _, ⟨⟨y₂, _, hsum, z₂, _, hz₂, he₂⟩, z₁, _, hz₁, he₁⟩⟩
      simp [Function.update] at hz₁ hz₂
      subst z₁
      subst z₂
      have h0₁ : (Function.update (Function.update env 2 y₁) 1 y₁) 0 = encode N v := by
        simp [Function.update, h0]
      have h0₂ : (Function.update (Function.update (Function.update env 2 y₁) 3 y₂) 1 y₂) 0 =
          encode N v := by
        simp [Function.update, h0]
      rw [ih₁ hs₁ _ h0₁, Function.update_self] at he₁
      rw [ih₂ hs₂ _ h0₂, Function.update_self] at he₂
      rw [← he₁, ← he₂, hsum]
    · intro heq
      have hb₁ : s₁.eval v ≤ (termBound s₁).eval env := eval_le_termBound hs₁ v env h0
      refine ⟨s₁.eval v, hb₁, ⟨?_, ?_⟩⟩
      · have h0' : (Function.update env 2 (s₁.eval v)) 0 = encode N v := by
          simp [Function.update, h0]
        have hb₂ : s₂.eval v ≤ (termBound s₂).eval (Function.update env 2 (s₁.eval v)) :=
          eval_le_termBound hs₂ v _ h0'
        refine ⟨s₂.eval v, hb₂, heq.symm, s₂.eval v, le_rfl, rfl, ?_⟩
        have h0₂ : (Function.update
            (Function.update (Function.update env 2 (s₁.eval v)) 3 (s₂.eval v))
            1 (s₂.eval v)) 0 = encode N v := by
          simp [Function.update, h0]
        rw [ih₂ hs₂ _ h0₂, Function.update_self]
      · refine ⟨s₁.eval v, le_rfl, rfl, ?_⟩
        have h0₁ : (Function.update (Function.update env 2 (s₁.eval v)) 1 (s₁.eval v)) 0 =
            encode N v := by
          simp [Function.update, h0]
        rw [ih₁ hs₁ _ h0₁, Function.update_self]
  | mul s₁ s₂ ih₁ ih₂ =>
    have hs₁ : ∀ i ∈ s₁.vars, i < N := fun i hi => ht i (Finset.mem_union_left _ hi)
    have hs₂ : ∀ i ∈ s₂.vars, i < N := fun i hi => ht i (Finset.mem_union_right _ hi)
    simp only [evalEq, Fm.Holds, Tm.eval,
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 2),
      Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
      Function.update_of_ne (by decide : (2 : ℕ) ≠ 3),
      Function.update_self]
    constructor
    · rintro ⟨y₁, _, ⟨⟨y₂, _, hprod, z₂, _, hz₂, he₂⟩, z₁, _, hz₁, he₁⟩⟩
      simp [Function.update] at hz₁ hz₂
      subst z₁
      subst z₂
      have h0₁ : (Function.update (Function.update env 2 y₁) 1 y₁) 0 = encode N v := by
        simp [Function.update, h0]
      have h0₂ : (Function.update (Function.update (Function.update env 2 y₁) 3 y₂) 1 y₂) 0 =
          encode N v := by
        simp [Function.update, h0]
      rw [ih₁ hs₁ _ h0₁, Function.update_self] at he₁
      rw [ih₂ hs₂ _ h0₂, Function.update_self] at he₂
      rw [← he₁, ← he₂, hprod]
    · intro heq
      have hb₁ : s₁.eval v ≤ (termBound s₁).eval env := eval_le_termBound hs₁ v env h0
      refine ⟨s₁.eval v, hb₁, ⟨?_, ?_⟩⟩
      · have h0' : (Function.update env 2 (s₁.eval v)) 0 = encode N v := by
          simp [Function.update, h0]
        have hb₂ : s₂.eval v ≤ (termBound s₂).eval (Function.update env 2 (s₁.eval v)) :=
          eval_le_termBound hs₂ v _ h0'
        refine ⟨s₂.eval v, hb₂, heq.symm, s₂.eval v, le_rfl, rfl, ?_⟩
        have h0₂ : (Function.update
            (Function.update (Function.update env 2 (s₁.eval v)) 3 (s₂.eval v))
            1 (s₂.eval v)) 0 = encode N v := by
          simp [Function.update, h0]
        rw [ih₂ hs₂ _ h0₂, Function.update_self]
      · refine ⟨s₁.eval v, le_rfl, rfl, ?_⟩
        have h0₁ : (Function.update (Function.update env 2 (s₁.eval v)) 1 (s₁.eval v)) 0 =
            encode N v := by
          simp [Function.update, h0]
        rw [ih₁ hs₁ _ h0₁, Function.update_self]

private def updCode : ℕ → Fm
  | 0 =>
    .bex 3 (.var 0)
      (.bex 4 (.var 0)
        (.and (.eq (tmPair (.var 3) (.var 4)) (.var 0))
          (.eq (tmPair (.var 2) (.var 4)) (.var 1))))
  | i + 1 =>
    .bex 3 (.var 0)
      (.bex 4 (.var 0)
        (.bex 5 (.var 1)
          (.and (.eq (tmPair (.var 3) (.var 4)) (.var 0))
            (.and (.eq (tmPair (.var 3) (.var 5)) (.var 1))
              (.bex 0 (.var 4)
                (.and (.eq (.var 0) (.var 4))
                  (.bex 1 (.var 5)
                    (.and (.eq (.var 1) (.var 5)) (updCode i)))))))))

private lemma updCode_proper (i : ℕ) : (updCode i).Proper := by
  induction i with
  | zero => simp [updCode, Fm.Proper, Tm.vars]
  | succ i ih => simp [updCode, Fm.Proper, Tm.vars, ih]

private lemma updCode_vars (i : ℕ) : (updCode i).vars ⊆ {0, 1, 2, 3, 4, 5} := by
  induction i with
  | zero =>
    simp [updCode, Fm.vars, tmPair_vars, Tm.vars, Finset.insert_subset_iff,
      Finset.singleton_subset_iff]
  | succ i ih =>
    simp [updCode, Fm.vars, tmPair_vars, Tm.vars, Finset.insert_subset_iff, ih]

private lemma updCode_holds {N i : ℕ} (hi : i < N) (v env : ℕ → ℕ)
    (h0 : env 0 = encode N v) :
    (updCode i).Holds env ↔ env 1 = encode N (Function.update v i (env 2)) := by
  induction i generalizing N v env with
  | zero =>
    rcases N with _ | n
    · exact absurd hi (Nat.not_lt_zero _)
    · rw [encode_update_zero]
      simp only [updCode, Fm.Holds, Tm.eval, tmPair_eval,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (2 : ℕ) ≠ 3),
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 4),
        Function.update_self, h0, encode]
      constructor
      · rintro ⟨a, _, b, _, hab, h1⟩
        have hb := (pair_inj hab).2
        rw [hb] at h1
        exact h1.symm
      · intro heq
        refine ⟨v 0, le_pair_left _ _, encode n (fun k => v (k + 1)), le_pair_right _ _, rfl, ?_⟩
        exact heq.symm
  | succ i ih =>
    rcases N with _ | n
    · exact absurd hi (Nat.not_lt_zero _)
    · rw [encode_update_succ]
      simp only [updCode, Fm.Holds, Tm.eval, tmPair_eval,
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 5),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (0 : ℕ) ≠ 3),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 5),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (1 : ℕ) ≠ 3),
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 5),
        Function.update_of_ne (by decide : (3 : ℕ) ≠ 4),
        Function.update_of_ne (by decide : (4 : ℕ) ≠ 5),
        Function.update_self, h0, encode]
      constructor
      · rintro ⟨a, _, b, _, c, _, h0eq, h1eq, x₀, _, hx₀, x₁, _, hx₁, hupd⟩
        simp [Function.update] at hx₀ hx₁
        subst x₀
        subst x₁
        have h0inj := pair_inj h0eq
        have h0' : (Function.update
            (Function.update (Function.update (Function.update (Function.update env 3 a) 4 b) 5 c) 0 b) 1 c) 0 =
            encode n (fun k => v (k + 1)) := by
          simp [Function.update, ← h0inj.2]
        have h2' : (Function.update
            (Function.update (Function.update (Function.update (Function.update env 3 a) 4 b) 5 c) 0 b) 1 c) 2 =
            env 2 := by
          simp [Function.update]
        rw [ih (Nat.succ_lt_succ_iff.mp hi) (fun k => v (k + 1)) _ h0', h2', Function.update_self] at hupd
        rw [← h1eq, h0inj.1, hupd]
      · intro heq
        let rest := encode n (Function.update (fun k => v (k + 1)) i (env 2))
        refine ⟨v 0, le_pair_left _ _, encode n (fun k => v (k + 1)), le_pair_right _ _,
          rest, ?_, rfl, heq.symm, encode n (fun k => v (k + 1)), le_rfl, rfl, rest, le_rfl, rfl, ?_⟩
        · rw [heq]
          exact le_pair_right _ _
        · have h0' : (Function.update
              (Function.update
                (Function.update (Function.update (Function.update env 3 (v 0)) 4 (encode n (fun k => v (k + 1)))) 5 rest)
                0 (encode n (fun k => v (k + 1))))
              1 rest) 0 = encode n (fun k => v (k + 1)) := by
            simp [Function.update]
          rw [ih (Nat.succ_lt_succ_iff.mp hi) (fun k => v (k + 1)) _ h0']
          simp [Function.update, rest]

private def tr (N : ℕ) : Fm → Fm
  | .eq s t =>
    .bex 1 (termBound s) (.and (evalEq s) (evalEq t))
  | .neg φ => .neg (tr N φ)
  | .and φ ψ => .and (tr N φ) (tr N ψ)
  | .bex i t φ =>
    .bex 1 (termBound t)
      (.and (evalEq t)
        (.bex 2 (.var 1)
          (.bex 3 (codeBound N (.add (.var 0) (.var 2)))
            (.and
              (.bex 1 (.var 3) (.and (.eq (.var 1) (.var 3)) (updCode i)))
              (.bex 0 (.var 3) (.and (.eq (.var 0) (.var 3)) (tr N φ)))))))

private lemma tr_proper (N : ℕ) (φ : Fm) : (tr N φ).Proper := by
  induction φ with
  | eq s t =>
    have h1 : 1 ∉ (termBound s).vars := fun h => by
      have := termBound_vars s h
      simp at this
    simp [tr, Fm.Proper, h1, evalEq_proper]
  | neg φ ih => simp [tr, Fm.Proper, ih]
  | and φ ψ ih₁ ih₂ => simp [tr, Fm.Proper, ih₁, ih₂]
  | bex i t φ ih =>
    have h1 : 1 ∉ (termBound t).vars := fun h => by
      have := termBound_vars t h
      simp at this
    have h3 : 3 ∉ (codeBound N (.add (.var 0) (.var 2))).vars := fun h => by
      have := codeBound_vars N (.add (.var 0) (.var 2)) h
      simp [Tm.vars] at this
    simp [tr, Fm.Proper, Tm.vars, h1, h3, evalEq_proper, updCode_proper, ih]

private lemma tr_vars (N : ℕ) (φ : Fm) : (tr N φ).vars ⊆ {0, 1, 2, 3, 4, 5} := by
  induction φ with
  | eq s t =>
    have hs : (termBound s).vars ⊆ {0, 1, 2, 3, 4, 5} :=
      Finset.Subset.trans (termBound_vars s) (by decide)
    have hes : (evalEq s).vars ⊆ {0, 1, 2, 3, 4, 5} :=
      Finset.Subset.trans (evalEq_vars s) (by decide)
    have het : (evalEq t).vars ⊆ {0, 1, 2, 3, 4, 5} :=
      Finset.Subset.trans (evalEq_vars t) (by decide)
    simp [tr, Fm.vars, Finset.insert_subset_iff, Finset.union_subset_iff, hs, hes, het]
  | neg φ ih => simpa [tr, Fm.vars] using ih
  | and φ ψ ih₁ ih₂ =>
    simp only [tr, Fm.vars]
    exact Finset.union_subset ih₁ ih₂
  | bex i t φ ih =>
    have ht : (termBound t).vars ⊆ {0, 1, 2, 3, 4, 5} :=
      Finset.Subset.trans (termBound_vars t) (by decide)
    have het : (evalEq t).vars ⊆ {0, 1, 2, 3, 4, 5} :=
      Finset.Subset.trans (evalEq_vars t) (by decide)
    have hc : (codeBound N (.add (.var 0) (.var 2))).vars ⊆ {0, 1, 2, 3, 4, 5} := by
      refine Finset.Subset.trans (codeBound_vars N (.add (.var 0) (.var 2))) ?_
      simp [Tm.vars, Finset.singleton_subset_iff]
    simp [tr, Fm.vars, Tm.vars, Finset.insert_subset_iff, Finset.union_subset_iff,
      ht, het, hc, updCode_vars i, ih]

private lemma tr_holds {N : ℕ} {φ : Fm} (hφ : ∀ i ∈ φ.vars, i < N)
    (v env : ℕ → ℕ) (h0 : env 0 = encode N v) :
    (tr N φ).Holds env ↔ φ.Holds v := by
  induction φ generalizing v env with
  | eq s t =>
    have hs : ∀ i ∈ s.vars, i < N := fun i hi => hφ i (Finset.mem_union_left _ hi)
    have ht : ∀ i ∈ t.vars, i < N := fun i hi => hφ i (Finset.mem_union_right _ hi)
    simp only [tr, Fm.Holds]
    constructor
    · rintro ⟨y, _, hes, het⟩
      have h0' : (Function.update env 1 y) 0 = encode N v := by simp [Function.update, h0]
      rw [evalEq_holds hs v _ h0', Function.update_self] at hes
      rw [evalEq_holds ht v _ h0', Function.update_self] at het
      exact hes.symm.trans het
    · intro heq
      refine ⟨s.eval v, eval_le_termBound hs v env h0, ?_, ?_⟩
      · have h0' : (Function.update env 1 (s.eval v)) 0 = encode N v := by
          simp [Function.update, h0]
        rw [evalEq_holds hs v _ h0', Function.update_self]
      · have h0' : (Function.update env 1 (s.eval v)) 0 = encode N v := by
          simp [Function.update, h0]
        rw [evalEq_holds ht v _ h0', Function.update_self]
        exact heq
  | neg φ ih =>
    simp only [tr, Fm.Holds]
    exact not_congr (ih hφ v env h0)
  | and φ ψ ih₁ ih₂ =>
    simp only [tr, Fm.Holds]
    exact and_congr
      (ih₁ (fun i hi => hφ i (Finset.mem_union_left _ hi)) v env h0)
      (ih₂ (fun i hi => hφ i (Finset.mem_union_right _ hi)) v env h0)
  | bex i t φ ih =>
    have hi : i < N := hφ i (Finset.mem_insert_self _ _)
    have ht : ∀ j ∈ t.vars, j < N := fun j hj =>
      hφ j (Finset.mem_insert_of_mem (Finset.mem_union_left _ hj))
    have hsub : ∀ j ∈ φ.vars, j < N := fun j hj =>
      hφ j (Finset.mem_insert_of_mem (Finset.mem_union_right _ hj))
    simp only [tr, Fm.Holds, Tm.eval, Function.update_self]
    constructor
    · rintro ⟨b, _, het, m, hm, c', _, ⟨y₁, _, hy₁, hupd⟩, ⟨y₀, _, hy₀, htr⟩⟩
      simp [Function.update] at hy₁ hy₀
      subst y₁
      subst y₀
      have h0₁ : (Function.update env 1 b) 0 = encode N v := by simp [Function.update, h0]
      rw [evalEq_holds ht v _ h0₁, Function.update_self] at het
      have h0_upd : (Function.update
          (Function.update (Function.update (Function.update env 1 b) 2 m) 3 c') 1 c') 0 =
          encode N v := by
        simp [Function.update, h0]
      rw [updCode_holds hi v _ h0_upd, Function.update_self] at hupd
      have h2_upd : (Function.update
          (Function.update (Function.update (Function.update env 1 b) 2 m) 3 c') 1 c') 2 = m := by
        simp [Function.update]
      rw [h2_upd] at hupd
      have h0_tr : (Function.update
          (Function.update (Function.update (Function.update env 1 b) 2 m) 3 c') 0 c') 0 =
          encode N (Function.update v i m) := by
        simp [hupd]
      rw [ih hsub (Function.update v i m) _ h0_tr] at htr
      exact ⟨m, het ▸ hm, htr⟩
    · rintro ⟨m, hm, hhold⟩
      let b := t.eval v
      let env₁ := Function.update env 1 b
      let env₂ := Function.update env₁ 2 m
      let c' := encode N (Function.update v i m)
      have hb : b ≤ (termBound t).eval env := eval_le_termBound ht v env h0
      have h0₁ : env₁ 0 = encode N v := by simp [env₁, h0]
      have het : (evalEq t).Holds env₁ := by
        rw [evalEq_holds ht v env₁ h0₁]
        simp [env₁, b]
      have hc' : c' ≤ (codeBound N (.add (.var 0) (.var 2))).eval env₂ := by
        apply encode_le_codeBound
        intro j hj
        simp only [Tm.eval, env₂, env₁, Function.update_self,
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 2),
          Function.update_of_ne (by decide : (0 : ℕ) ≠ 1), h0]
        by_cases hji : j = i
        · subst hji
          simp only [Function.update_self]
          exact Nat.le_add_left _ _
        · rw [Function.update_of_ne hji]
          exact le_trans (le_encode hj v) (Nat.le_add_right _ _)
      refine ⟨b, hb, het, m, hm, c', hc', ?_, ?_⟩
      · refine ⟨c', le_rfl, rfl, ?_⟩
        have h0_upd : (Function.update (Function.update env₂ 3 c') 1 c') 0 = encode N v := by
          simp [env₂, env₁, Function.update, h0]
        rw [updCode_holds hi v _ h0_upd, Function.update_self]
        simp [env₂, c']
      · refine ⟨c', le_rfl, rfl, ?_⟩
        have h0_tr : (Function.update (Function.update env₂ 3 c') 0 c') 0 =
            encode N (Function.update v i m) := by
          simp [c']
        rw [ih hsub (Function.update v i m) _ h0_tr]
        exact hhold

private def wrap (n : ℕ) (φ : Fm) : Fm :=
  .bex 1 (tmPair (.var 0) (zeroCode n))
    (.and (.eq (.var 1) (tmPair (.var 0) (zeroCode n)))
      (.bex 0 (.var 1) (.and (.eq (.var 0) (.var 1)) (tr (n + 1) φ))))

private lemma wrap_proper (n : ℕ) (φ : Fm) : (wrap n φ).Proper := by
  have h1 : 1 ∉ (tmPair (.var 0) (zeroCode n)).vars := by
    simp [tmPair_vars, Tm.vars, zeroCode_vars]
  simp [wrap, Fm.Proper, Tm.vars, h1, tr_proper]

private lemma wrap_vars (n : ℕ) (φ : Fm) : (wrap n φ).vars ⊆ {0, 1, 2, 3, 4, 5} := by
  simp [wrap, Fm.vars, tmPair_vars, Tm.vars, zeroCode_vars, Finset.insert_subset_iff,
    tr_vars (n + 1) φ]

private lemma wrap_holds {n : ℕ} {φ : Fm} (hφ : ∀ i ∈ φ.vars, i < n + 1)
    (v : ℕ → ℕ) :
    (wrap n φ).Holds v ↔ φ.Holds (fun i => if i = 0 then v 0 else 0) := by
  let v₀ : ℕ → ℕ := fun i => if i = 0 then v 0 else 0
  have henc : encode (n + 1) v₀ = pair (v 0) (encode n (fun _ => 0)) := by
    simp only [encode, v₀, if_pos rfl]
    exact congrArg (pair (v 0)) (congrArg (encode n) (funext fun i =>
      if_neg (Nat.succ_ne_zero i)))
  simp only [wrap, Fm.Holds, Tm.eval, tmPair_eval, zeroCode_eval,
    Function.update_of_ne (by decide : (0 : ℕ) ≠ 1),
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 0),
    Function.update_self]
  constructor
  · rintro ⟨c₁, _, rfl, c₀, _, hc₀, htr⟩
    subst c₀
    have h0 : (Function.update (Function.update v 1 (pair (v 0) (encode n (fun _ => 0)))) 0
        (pair (v 0) (encode n (fun _ => 0)))) 0 = encode (n + 1) v₀ := by
      simp [henc]
    rwa [tr_holds hφ v₀ _ h0] at htr
  · intro hhold
    let c := pair (v 0) (encode n (fun _ => 0))
    refine ⟨c, le_rfl, rfl, c, le_rfl, rfl, ?_⟩
    have h0 : (Function.update (Function.update v 1 c) 0 c) 0 = encode (n + 1) v₀ := by
      simp [c, henc]
    rwa [tr_holds hφ v₀ _ h0]

theorem solution : type_of% @OMA.S_mo_263701.main := by
  refine ⟨6, ?_⟩
  rintro S ⟨k, ⟨φ, _, _, hdef⟩⟩
  let n : ℕ := φ.vars.sup id
  have hφ : ∀ i ∈ φ.vars, i < n + 1 := fun i hi =>
    Nat.lt_succ_of_le (Finset.le_sup (f := id) hi)
  refine ⟨wrap n φ, wrap_proper n φ, ?_, ?_⟩
  · exact le_trans (Finset.card_le_card (wrap_vars n φ)) (by decide)
  · intro v
    rw [wrap_holds hφ v]
    simpa using hdef (fun i => if i = 0 then v 0 else 0)

end Mo263701Proof

theorem OMA.solution : type_of% @OMA.S_mo_263701.main :=
  Mo263701Proof.solution
