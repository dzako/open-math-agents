import OMAStatements.S_mo_237188

open scoped Ordinal

namespace OMA.S_mo_237188

private def unary (a : Bool) (k c : ℕ) : Language Bool :=
  Set.range (fun n : ℕ => List.replicate (k * n + c) a)

private abbrev allA : Language Bool := unary false 1 0
private abbrev evenA : Language Bool := unary false 2 0
private abbrev oddB : Language Bool := unary true 2 1
private abbrev mixed : Language Bool := evenA + oddB

private theorem chainMaximal (a : Bool) (k c : ℕ) (hk : 0 < k) :
    maximalType (unary a k c) = ω := by
  classical
  let f : ℕ → List Bool := fun n => List.replicate (k * n + c) a
  have hmono : StrictMono (fun n : ℕ => k * n + c) := fun _ _ h =>
    Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left h hk) _
  have hf : Function.Injective f := by
    intro m n heq
    apply hmono.injective
    simpa [f] using congrArg List.length heq
  let W := {w : List Bool // w ∈ unary a k c}
  let e : ℕ ≃ W := Equiv.ofInjective f hf
  have hs (m n : ℕ) : (e m).val.Sublist (e n).val ↔ m ≤ n := by
    change (List.replicate (k * m + c) a).Sublist (List.replicate (k * n + c) a) ↔ m ≤ n
    rw [List.replicate_sublist_replicate]
    exact hmono.le_iff_le
  have htypes : extensionTypes (unary a k c) = {ω} := by
    ext o
    constructor
    · rintro ⟨r, hr, hExt, rfl⟩
      have : IsWellOrder W r := hr
      have hrel (m n : ℕ) : r (e m) (e n) ↔ m < n := by
        constructor
        · intro h
          rcases lt_trichotomy m n with hlt | heq | hgt
          · exact hlt
          · subst n
            exact (irrefl_of r _ h).elim
          · have hne : e n ≠ e m := fun heq => (Nat.ne_of_lt hgt) (e.injective heq)
            exact (asymm_of r h (hExt _ _ ((hs n m).2 hgt.le) hne)).elim
        · intro h
          have hne : e m ≠ e n := fun heq => (Nat.ne_of_lt h) (e.injective heq)
          exact hExt _ _ ((hs m n).2 h.le) hne
      let iso : ((· < ·) : ℕ → ℕ → Prop) ≃r r := ⟨e, by intro m n; exact hrel m n⟩
      exact Set.mem_singleton_iff.mpr (iso.ordinalType_congr.symm.trans Ordinal.type_nat_lt)
    · intro h
      have ho : o = ω := Set.mem_singleton_iff.mp h
      subst o
      let r : W → W → Prop := InvImage ((· < ·) : ℕ → ℕ → Prop) e.symm
      have hr : IsWellOrder W r := RelIso.IsWellOrder.preimage _ e.symm
      refine ⟨r, hr, ?_, ?_⟩
      · intro x y hxy hne
        change e.symm x < e.symm y
        have hle := (hs (e.symm x) (e.symm y)).mp (by simpa using hxy)
        exact lt_of_le_of_ne hle (fun heq => hne (e.symm.injective heq))
      · exact (RelIso.preimage e.symm ((· < ·) : ℕ → ℕ → Prop)).ordinalType_congr.trans
          Ordinal.type_nat_lt
  rw [maximalType, htypes, csSup_singleton]

private def unaryDFA (a : Bool) (k c : ℕ) (hk : 0 < k) : DFA Bool (Option (Fin k)) where
  step s b := if b = a then s.map (fun q => ⟨(q.val + 1) % k, Nat.mod_lt _ hk⟩) else none
  start := some ⟨0, hk⟩
  accept := {s | ∃ q : Fin k, s = some q ∧ q.val = c}

private theorem unaryEvalNone (a : Bool) (k c : ℕ) (hk : 0 < k) (w : List Bool) :
    (unaryDFA a k c hk).evalFrom none w = none := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [DFA.evalFrom_cons]
    simpa [unaryDFA] using ih

private theorem unaryEval (a : Bool) (k c : ℕ) (hk : 0 < k) (w : List Bool) (i : ℕ) :
    (unaryDFA a k c hk).evalFrom (some ⟨i % k, Nat.mod_lt _ hk⟩) w =
      if ∀ b ∈ w, b = a then some ⟨(i + w.length) % k, Nat.mod_lt _ hk⟩ else none := by
  induction w generalizing i with
  | nil => simp
  | cons b w ih =>
    by_cases hb : b = a
    · subst b
      rw [DFA.evalFrom_cons]
      rw [show (unaryDFA a k c hk).step (some ⟨i % k, Nat.mod_lt _ hk⟩) a =
        some ⟨(i % k + 1) % k, Nat.mod_lt _ hk⟩ by simp [unaryDFA]]
      simpa [Nat.mod_add_mod, Nat.add_left_comm, Nat.add_assoc, Nat.add_comm]
        using ih (i + 1)
    · rw [DFA.evalFrom_cons]
      simpa [unaryDFA, hb] using unaryEvalNone a k c hk w

private theorem unaryRegular (a : Bool) (k c : ℕ) (hc : c < k) : (unary a k c).IsRegular := by
  have hk : 0 < k := Nat.zero_lt_of_lt hc
  refine ⟨Option (Fin k), inferInstance, unaryDFA a k c hk, ?_⟩
  ext w
  change (∃ q : Fin k, (unaryDFA a k c hk).evalFrom (some ⟨0, hk⟩) w = some q ∧
    q.val = c) ↔ ∃ n : ℕ, List.replicate (k * n + c) a = w
  rw [show (some (⟨0, hk⟩ : Fin k)) = some ⟨0 % k, Nat.mod_lt _ hk⟩ by simp,
    unaryEval]
  by_cases hw : ∀ b ∈ w, b = a
  · rw [if_pos hw]
    simp only [Nat.zero_add, Option.some.injEq, exists_eq_left']
    constructor
    · intro hlen
      refine ⟨w.length / k, ?_⟩
      have h := Nat.mod_add_div w.length k
      rw [hlen] at h
      rw [add_comm] at h
      rw [h]
      exact (List.eq_replicate_length.mpr hw).symm
    · rintro ⟨n, rfl⟩
      simp [Nat.add_mod, Nat.mod_eq_of_lt hc]
  · simp only [hw, if_false, reduceCtorEq, false_and, exists_false, false_iff]
    rintro ⟨n, rfl⟩
    exact hw fun b hb => (List.mem_replicate.mp hb).2

private theorem extensionTypes_bdd (L : Language Bool) : BddAbove (extensionTypes L) := by
  refine ⟨(Order.succ (Cardinal.mk (Words L))).ord, ?_⟩
  rintro o ⟨r, hr, _, rfl⟩
  have := hr
  exact (Cardinal.card_le_iff.mp (Ordinal.card_type r).le).le

private def mixedWord : ℕ ⊕ ℕ → List Bool
  | .inl i => List.replicate (2 * i) false
  | .inr j => List.replicate (2 * j + 1) true

@[simp] private theorem mixedWord_length_inl (i : ℕ) : (mixedWord (.inl i)).length = 2 * i := by
  simp [mixedWord]

@[simp] private theorem mixedWord_length_inr (j : ℕ) : (mixedWord (.inr j)).length = 2 * j + 1 := by
  simp [mixedWord]

private theorem mixedWord_bij : Function.Injective mixedWord := by
  intro x y h
  have hlen := congrArg List.length h
  cases x <;> cases y <;> simp only [mixedWord_length_inl, mixedWord_length_inr] at hlen
  · exact congrArg Sum.inl (by omega)
  · omega
  · omega
  · exact congrArg Sum.inr (by omega)

private theorem mixedWord_range : Set.range mixedWord = mixed := by
  ext w
  show (∃ x, mixedWord x = w) ↔ ((∃ i : ℕ, List.replicate (2 * i + 0) false = w) ∨
    (∃ j : ℕ, List.replicate (2 * j + 1) true = w))
  constructor
  · rintro ⟨i | j, rfl⟩
    · left; exact ⟨i, by simp [mixedWord]⟩
    · right; exact ⟨j, rfl⟩
  · rintro (⟨i, rfl⟩ | ⟨j, rfl⟩)
    · exact ⟨.inl i, by simp [mixedWord]⟩
    · exact ⟨.inr j, rfl⟩

private noncomputable def mixedEquiv : (ℕ ⊕ ℕ) ≃ Words mixed :=
  (Equiv.ofInjective mixedWord mixedWord_bij).trans (Equiv.setCongr mixedWord_range)

private theorem mixedEquiv_val (s : ℕ ⊕ ℕ) : (mixedEquiv s).val = mixedWord s := by
  rfl

private theorem mixedLex_extends {s t : ℕ ⊕ ℕ}
    (h : (mixedWord s).Sublist (mixedWord t)) (hne : s ≠ t) :
    Sum.Lex (· < ·) (· < ·) s t := by
  have hle := h.length_le
  cases s with
  | inl i =>
    cases t with
    | inl j =>
      simp only [mixedWord_length_inl] at hle
      apply Sum.Lex.inl
      have hij : i ≠ j := fun e => hne (congrArg Sum.inl e)
      omega
    | inr j => exact Sum.Lex.sep _ _
  | inr i =>
    cases t with
    | inl j =>
      have ha : true ∈ mixedWord (.inr i) := by simp [mixedWord]
      have := h.subset ha
      simp [mixedWord] at this
    | inr j =>
      simp only [mixedWord_length_inr] at hle
      apply Sum.Lex.inr
      have hij : i ≠ j := fun e => hne (congrArg Sum.inr e)
      omega

private theorem mixedType_lower : ω + ω ≤ maximalType mixed := by
  let r : Words mixed → Words mixed → Prop := fun a b => Sum.Lex (· < ·) (· < ·) (mixedEquiv.symm a) (mixedEquiv.symm b)
  have hr : IsWellOrder (Words mixed) r := mixedEquiv.symm.injective.isWellOrder (Sum.Lex (· < ·) (· < ·))
  have := hr
  apply le_csSup (extensionTypes_bdd mixed)
  refine ⟨r, hr, ?_, ?_⟩
  · intro a b hab hne
    refine mixedLex_extends ?_ (fun h => hne (mixedEquiv.symm.injective h))
    rwa [← mixedEquiv_val, ← mixedEquiv_val, mixedEquiv.apply_symm_apply, mixedEquiv.apply_symm_apply]
  · have e : r ≃r Sum.Lex (· < ·) (· < ·) :=
      { toEquiv := mixedEquiv.symm, map_rel_iff' := Iff.rfl }
    rw [e.ordinalType_congr, Ordinal.type_sum_lex, Ordinal.type_nat_lt]

private theorem card_one_from_word {L : Language Bool} {n : ℕ}
    (existsWord : ∃! w : List Bool, w ∈ L ∧ w.length = n) : lengthProfile L n = 1 := by
  obtain ⟨w, hw, only⟩ := existsWord
  let : Unique {u : List Bool // u ∈ L ∧ u.length = n} :=
    ⟨⟨w, hw⟩, fun u => Subtype.ext (only u.val u.property)⟩
  simp [lengthProfile]

private theorem allA_profile (n : ℕ) : lengthProfile allA n = 1 := by
  apply card_one_from_word
  refine ⟨List.replicate n false, ⟨⟨n, by simp⟩, by simp⟩, ?_⟩
  rintro w ⟨⟨i, rfl⟩, hlen⟩
  simp only [List.length_replicate, one_mul, Nat.add_zero] at hlen ⊢
  rw [hlen]

private theorem mixed_each_length (n : ℕ) : ∃! w : List Bool, w ∈ mixed ∧ w.length = n := by
  let w : List Bool := List.replicate n (n % 2 == 1)
  refine ⟨w, ⟨?_, by simp [w]⟩, ?_⟩
  · rw [← mixedWord_range]
    by_cases h : n % 2 = 0
    · refine ⟨.inl (n / 2), ?_⟩
      have hlen : 2 * (n / 2) = n := by omega
      simp [mixedWord, w, h, hlen]
    · refine ⟨.inr (n / 2), ?_⟩
      have h' : n % 2 = 1 := by omega
      have hlen : 2 * (n / 2) + 1 = n := by omega
      simp [mixedWord, w, h', hlen]
  · rintro v ⟨hv, hlen⟩
    rw [← mixedWord_range] at hv
    obtain ⟨i | j, rfl⟩ := hv
    · simp only [mixedWord_length_inl] at hlen
      have h : n % 2 = 0 := by omega
      simp [mixedWord, w, h, hlen]
    · simp only [mixedWord_length_inr] at hlen
      have h : n % 2 = 1 := by omega
      simp [mixedWord, w, h, hlen]

private theorem mixed_profile (n : ℕ) : lengthProfile mixed n = 1 :=
  card_one_from_word (mixed_each_length n)

private theorem evenA_profile_one : lengthProfile evenA 1 = 0 := by
  have : IsEmpty {w : List Bool // w ∈ evenA ∧ w.length = 1} := by
    refine ⟨?_⟩
    rintro ⟨v, ⟨i, rfl⟩, hlen⟩
    simp only [List.length_replicate] at hlen
    omega
  simp [lengthProfile]

end OMA.S_mo_237188

open OMA.S_mo_237188

theorem OMA.solution : type_of% @OMA.S_mo_237188.main := by
  have hAll : allA.IsRegular := unaryRegular false 1 0 (by decide)
  have hEven : evenA.IsRegular := unaryRegular false 2 0 (by decide)
  have hMixed : mixed.IsRegular := hEven.add (unaryRegular true 2 1 (by decide))
  have hallType := chainMaximal false 1 0 (by decide)
  have hevenType := chainMaximal false 2 0 (by decide)
  constructor
  · intro determined
    have hProfiles : lengthProfile allA = lengthProfile mixed := by
      funext n
      rw [allA_profile, mixed_profile]
    have hTypes := determined Bool allA mixed hAll hMixed hProfiles
    have hUpper : maximalType mixed = ω := hTypes.symm.trans hallType
    have hLower := mixedType_lower
    rw [hUpper] at hLower
    exact (not_le_of_gt (lt_add_of_pos_right ω Ordinal.omega0_pos)) hLower
  · intro determined
    have hTypes : maximalType allA = maximalType evenA := hallType.trans hevenType.symm
    have hOne := congrFun (determined Bool allA evenA hAll hEven hTypes) 1
    rw [allA_profile, evenA_profile_one] at hOne
    exact Nat.one_ne_zero hOne
