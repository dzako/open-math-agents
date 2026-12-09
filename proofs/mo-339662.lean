import OMAStatements.S_mo_339662
import Mathlib.Tactic

open OMA.S_mo_339662

namespace OMA.P_mo_339662

lemma mem_wordsThrough_iff (m : ℕ) (w : Word) : w ∈ wordsThrough m ↔ w.length ≤ m := by
  induction m generalizing w with
  | zero =>
    simp [wordsThrough]
  | succ m ih =>
    cases w with
    | nil =>
      simp [wordsThrough]
    | cons b u =>
      cases b <;> simp [wordsThrough, ih]

lemma length_binary_le_longest {n : ℕ} (k : Candidate n) : (binary k).length ≤ longest n := by
  unfold longest
  exact Finset.le_sup (f := fun k : Candidate n => (binary k).length) (Finset.mem_univ k)

lemma exists_equiv_query (n : ℕ) (q : Word) :
    ∃ q' ∈ queries n, ∀ k : Candidate n, truth q' k = truth q k := by
  by_cases hq : q.length ≤ longest n + 1
  · refine ⟨q, ?_, fun _ => rfl⟩
    simpa [queries, mem_wordsThrough_iff] using hq
  · refine ⟨List.replicate (longest n + 1) false, ?_, ?_⟩
    · simp [queries, mem_wordsThrough_iff]
    · intro k
      have hk : (binary k).length ≤ longest n := length_binary_le_longest k
      have h1 : ¬ (List.replicate (longest n + 1) false <:+: binary k) := by
        intro hinf
        have hlen := hinf.length_le
        simp at hlen
        omega
      have h2 : ¬ (q <:+: binary k) := by
        intro hinf
        have hlen := hinf.length_le
        omega
      simp [truth, h1, h2]

lemma step_congr {n : ℕ} (S : State n) {q q' : Word}
    (h : ∀ k : Candidate n, truth q' k = truth q k) (b : Bool) :
    step S q' b = step S q b := by
  simp [step, h]

lemma possible_step_iff {n : ℕ} (S : State n) (q : Word) (b : Bool) (k : Candidate n) (e : ℕ) :
    possible (step S q b) k e ↔ possible S k ((if truth q k = b then 0 else 1) + e) := by
  by_cases htb : truth q k = b
  · simp [possible, step, htb]
  · simp [possible, step, htb]

lemma accepted_true_step_iff {n : ℕ} (S : State n) (q : Word) (b : Bool) (k : Candidate n) (e : ℕ) :
    accepted true (step S q b) k e ↔ accepted true S k ((if truth q k = b then 0 else 1) + e) := by
  by_cases htb : truth q k = b
  · simp [accepted, step, htb]
  · simp [accepted, step, htb]

lemma wins_ask_iff {n : ℕ} (S : State n) (q : Word) (y z : Tree n) :
    Wins S (.ask q y z) ↔ Wins (step S q true) y ∧ Wins (step S q false) z := by
  constructor
  · intro hw
    constructor
    · intro h a hp k hk
      apply hw ((q, true) :: h) a (Play.yes hp) k
      simpa [errors, possible_step_iff] using hk
    · intro h a hp k hk
      apply hw ((q, false) :: h) a (Play.no hp) k
      simpa [errors, possible_step_iff] using hk
  · rintro ⟨hy, hz⟩ h a hp k hk
    cases hp with
    | yes hp' =>
      apply hy _ _ hp' k
      simpa [errors, possible_step_iff] using hk
    | no hp' =>
      apply hz _ _ hp' k
      simpa [errors, possible_step_iff] using hk

lemma winsBy_true_ask_iff {n : ℕ} (S : State n) (q : Word) (y z : Tree n) :
    WinsBy true S (.ask q y z) ↔
      WinsBy true (step S q true) y ∧ WinsBy true (step S q false) z := by
  constructor
  · intro hw
    constructor
    · intro h a hp k hk
      apply hw ((q, true) :: h) a (Play.yes hp) k
      simpa [errors, accepted_true_step_iff] using hk
    · intro h a hp k hk
      apply hw ((q, false) :: h) a (Play.no hp) k
      simpa [errors, accepted_true_step_iff] using hk
  · rintro ⟨hy, hz⟩ h a hp k hk
    cases hp with
    | yes hp' =>
      apply hy _ _ hp' k
      simpa [errors, accepted_true_step_iff] using hk
    | no hp' =>
      apply hz _ _ hp' k
      simpa [errors, accepted_true_step_iff] using hk

lemma exists_option_eq_iff_card_le_one {α : Type*} [DecidableEq α] (A : Finset α) :
    (∃ a : Option α, ∀ k ∈ A, a = some k) ↔ A.card ≤ 1 := by
  rw [Finset.card_le_one]
  constructor
  · rintro ⟨a, ha⟩ x hx y hy
    have h1 := ha x hx
    have h2 := ha y hy
    exact Option.some.inj (h1.symm.trans h2)
  · intro hA
    by_cases hne : A.Nonempty
    · obtain ⟨x, hx⟩ := hne
      refine ⟨some x, fun k hk => ?_⟩
      rw [hA x hx k hk]
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨none, by simp⟩

lemma wins_leaf_iff {n : ℕ} (S : State n) :
    (∃ a, Wins S (.leaf a)) ↔ (viable S).card ≤ 1 := by
  rw [← exists_option_eq_iff_card_le_one]
  constructor
  · rintro ⟨a, hw⟩
    refine ⟨a, fun k hk => ?_⟩
    apply hw [] a (Play.leaf a) k
    simp only [viable, Finset.mem_union] at hk
    rcases hk with hf | hs
    · exact Or.inl ⟨hf, by simp [errors]⟩
    · exact Or.inr ⟨hs, by simp [errors]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, fun h a' hp k hk => ?_⟩
    cases hp
    apply ha k
    simp only [viable, Finset.mem_union]
    rcases hk with ⟨hf, _⟩ | ⟨hs, _⟩
    · exact Or.inl hf
    · exact Or.inr hs

lemma winsBy_true_leaf_iff {n : ℕ} (S : State n) :
    (∃ a, WinsBy true S (.leaf a)) ↔ S.spent.card ≤ 1 := by
  rw [← exists_option_eq_iff_card_le_one]
  constructor
  · rintro ⟨a, hw⟩
    refine ⟨a, fun k hk => ?_⟩
    apply hw [] a (Play.leaf a) k
    exact Or.inr ⟨hk, by simp [errors]⟩
  · rintro ⟨a, ha⟩
    refine ⟨a, fun h a' hp k hk => ?_⟩
    cases hp
    apply ha k
    simp only [accepted, ↓reduceIte, errors] at hk
    rcases hk with ⟨_, h01⟩ | ⟨hs, _⟩
    · omega
    · exact hs

lemma win_iff_exists_tree (n h : ℕ) (S : State n) :
    win h S = true ↔ ∃ T : Tree n, T.height ≤ h ∧ Wins S T := by
  induction h generalizing S with
  | zero =>
    simp only [win, decide_eq_true_eq]
    rw [← wins_leaf_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨.leaf a, by simp [OMA.S_mo_339662.Tree.height], ha⟩
    · rintro ⟨T, hT, hw⟩
      cases T with
      | leaf a => exact ⟨a, hw⟩
      | ask q y z => simp [OMA.S_mo_339662.Tree.height] at hT
  | succ h ih =>
    simp only [win, Bool.or_eq_true, decide_eq_true_eq]
    constructor
    · rintro (hc | ⟨q, _, ht, hf⟩)
      · rw [← wins_leaf_iff] at hc
        obtain ⟨a, ha⟩ := hc
        exact ⟨.leaf a, by simp [OMA.S_mo_339662.Tree.height], ha⟩
      · obtain ⟨Ty, hTy, hwy⟩ := (ih _).mp ht
        obtain ⟨Tz, hTz, hwz⟩ := (ih _).mp hf
        refine ⟨.ask q Ty Tz, ?_, (wins_ask_iff S q Ty Tz).mpr ⟨hwy, hwz⟩⟩
        simp only [OMA.S_mo_339662.Tree.height]
        omega
    · rintro ⟨T, hT, hw⟩
      cases T with
      | leaf a =>
        left
        exact (wins_leaf_iff S).mp ⟨a, hw⟩
      | ask q Ty Tz =>
        right
        simp only [OMA.S_mo_339662.Tree.height] at hT
        have hwyz := (wins_ask_iff S q Ty Tz).mp hw
        obtain ⟨q', hq'mem, hq'eq⟩ := exists_equiv_query n q
        refine ⟨q', hq'mem, ?_, ?_⟩
        · rw [step_congr S hq'eq true]
          exact (ih _).mpr ⟨Ty, by omega, hwyz.1⟩
        · rw [step_congr S hq'eq false]
          exact (ih _).mpr ⟨Tz, by omega, hwyz.2⟩

lemma exactWin_iff_exists_tree (n h : ℕ) (S : State n) :
    exactWin h S = true ↔ ∃ T : Tree n, FixedDepth T h ∧ WinsBy true S T := by
  induction h generalizing S with
  | zero =>
    simp only [exactWin, decide_eq_true_eq]
    rw [← winsBy_true_leaf_iff]
    constructor
    · rintro ⟨a, ha⟩
      exact ⟨.leaf a, trivial, ha⟩
    · rintro ⟨T, hT, hw⟩
      cases T with
      | leaf a => exact ⟨a, hw⟩
      | ask q y z => cases hT
  | succ h ih =>
    simp only [exactWin, decide_eq_true_eq]
    constructor
    · rintro ⟨q, _, ht, hf⟩
      obtain ⟨Ty, hTy, hwy⟩ := (ih _).mp ht
      obtain ⟨Tz, hTz, hwz⟩ := (ih _).mp hf
      exact ⟨.ask q Ty Tz, ⟨hTy, hTz⟩, (winsBy_true_ask_iff S q Ty Tz).mpr ⟨hwy, hwz⟩⟩
    · rintro ⟨T, hT, hw⟩
      cases T with
      | leaf a => cases hT
      | ask q Ty Tz =>
        have hwyz := (winsBy_true_ask_iff S q Ty Tz).mp hw
        obtain ⟨q', hq'mem, hq'eq⟩ := exists_equiv_query n q
        refine ⟨q', hq'mem, ?_, ?_⟩
        · rw [step_congr S hq'eq true]
          exact (ih _).mpr ⟨Ty, hT.1, hwyz.1⟩
        · rw [step_congr S hq'eq false]
          exact (ih _).mpr ⟨Tz, hT.2, hwyz.2⟩

lemma viable_step_subset {n : ℕ} (S : State n) (q : Word) (b : Bool) :
    viable (step S q b) ⊆ viable S := by
  intro k hk
  simp only [viable, step, Finset.mem_union, Finset.mem_filter] at hk ⊢
  tauto

lemma win_of_card_le_one {n : ℕ} (h : ℕ) (S : State n) (hc : (viable S).card ≤ 1) :
    win h S = true := by
  cases h with
  | zero => simp [win, hc]
  | succ h => simp [win, hc]

lemma exactWin_of_card_le_one {n : ℕ} (h : ℕ) (S : State n) (hc : (viable S).card ≤ 1) :
    exactWin h S = true := by
  induction h generalizing S with
  | zero =>
    simp only [exactWin, decide_eq_true_eq]
    have hsub : S.spent ⊆ viable S := Finset.subset_union_right
    exact (Finset.card_le_card hsub).trans hc
  | succ h ih =>
    simp only [exactWin, decide_eq_true_eq]
    refine ⟨[], ?_, ?_, ?_⟩
    · simp [queries, mem_wordsThrough_iff]
    · exact ih _ ((Finset.card_le_card (viable_step_subset S [] true)).trans hc)
    · exact ih _ ((Finset.card_le_card (viable_step_subset S [] false)).trans hc)

lemma win_mono {n : ℕ} {h₁ h₂ : ℕ} (hle : h₁ ≤ h₂) {S : State n} (hw : win h₁ S = true) :
    win h₂ S = true := by
  rw [win_iff_exists_tree] at hw ⊢
  obtain ⟨T, hT, hW⟩ := hw
  exact ⟨T, hT.trans hle, hW⟩

def pad {n : ℕ} : ℕ → Tree n → Tree n
  | 0, T => T
  | d + 1, .leaf a => .ask [] (pad d (.leaf a)) (pad d (.leaf a))
  | d + 1, .ask q y z => .ask q (pad d y) (pad d z)

lemma fixedDepth_pad {n : ℕ} (h : ℕ) (T : Tree n) (hh : T.height ≤ h) :
    FixedDepth (pad h T) h := by
  induction h generalizing T with
  | zero =>
    cases T with
    | leaf a => trivial
    | ask q y z => simp [OMA.S_mo_339662.Tree.height] at hh
  | succ h ih =>
    cases T with
    | leaf a =>
      exact ⟨ih (.leaf a) (by simp [OMA.S_mo_339662.Tree.height]), ih (.leaf a) (by simp [OMA.S_mo_339662.Tree.height])⟩
    | ask q y z =>
      simp only [OMA.S_mo_339662.Tree.height] at hh
      exact ⟨ih y (by omega), ih z (by omega)⟩

lemma play_pad {n : ℕ} (h : ℕ) (T : Tree n) (hh : T.height ≤ h) {r : Replies}
    {a : Option (Candidate n)} (hp : Play (pad h T) r a) :
    ∃ r₁ r₂, r = r₁ ++ r₂ ∧ Play T r₁ a := by
  induction h generalizing T r with
  | zero =>
    exact ⟨r, [], by simp, by simpa [pad] using hp⟩
  | succ h ih =>
    cases T with
    | leaf a0 =>
      simp only [pad] at hp
      cases hp with
      | yes hp' =>
        obtain ⟨r₁, r₂, hr, hpt⟩ := ih (.leaf a0) (by simp [OMA.S_mo_339662.Tree.height]) hp'
        cases hpt
        exact ⟨[], ([], true) :: r₂, by simpa using congrArg (([], true) :: ·) hr, Play.leaf _⟩
      | no hp' =>
        obtain ⟨r₁, r₂, hr, hpt⟩ := ih (.leaf a0) (by simp [OMA.S_mo_339662.Tree.height]) hp'
        cases hpt
        exact ⟨[], ([], false) :: r₂, by simpa using congrArg (([], false) :: ·) hr, Play.leaf _⟩
    | ask q y z =>
      simp only [OMA.S_mo_339662.Tree.height] at hh
      simp only [pad] at hp
      cases hp with
      | yes hp' =>
        obtain ⟨r₁, r₂, hr, hpt⟩ := ih y (by omega) hp'
        exact ⟨(q, true) :: r₁, r₂, by simp [hr], Play.yes hpt⟩
      | no hp' =>
        obtain ⟨r₁, r₂, hr, hpt⟩ := ih z (by omega) hp'
        exact ⟨(q, false) :: r₁, r₂, by simp [hr], Play.no hpt⟩

lemma errors_append {n : ℕ} (k : Candidate n) (r₁ r₂ : Replies) :
    errors k (r₁ ++ r₂) = errors k r₁ + errors k r₂ := by
  induction r₁ with
  | nil => simp [errors]
  | cons p r₁ ih =>
    rcases p with ⟨q, b⟩
    simp [errors, ih, Nat.add_assoc]

lemma exactWin_of_win {n h : ℕ} {S : State n} (hw : win h S = true) :
    exactWin h S = true := by
  rw [win_iff_exists_tree] at hw
  rw [exactWin_iff_exists_tree]
  obtain ⟨T, hT, hW⟩ := hw
  refine ⟨pad h T, fixedDepth_pad h T hT, ?_⟩
  intro r a hp k hk
  obtain ⟨r₁, r₂, hr, hpt⟩ := play_pad h T hT hp
  apply hW r₁ a hpt k
  subst hr
  rw [errors_append] at hk
  simp only [accepted, ↓reduceIte] at hk
  rcases hk with ⟨hf, he⟩ | ⟨hs, he⟩
  · exact Or.inl ⟨hf, by omega⟩
  · exact Or.inr ⟨hs, by omega⟩

-- Volume bound
def vol {n : ℕ} (h : ℕ) (S : State n) : ℕ :=
  S.fresh.card * (h + 1) + S.spent.card

lemma disjoint_step {n : ℕ} {S : State n} (hd : Disjoint S.fresh S.spent) (q : Word) (b : Bool) :
    Disjoint (step S q b).fresh (step S q b).spent := by
  rw [Finset.disjoint_left] at hd ⊢
  intro k hk1 hk2
  simp only [step, Finset.mem_filter, Finset.mem_union] at hk1 hk2
  rcases hk2 with ⟨hks, _⟩ | ⟨_, hne⟩
  · exact hd hk1.1 hks
  · exact hne hk1.2

lemma vol_step_add {n : ℕ} (h : ℕ) {S : State n} (hd : Disjoint S.fresh S.spent) (q : Word) :
    vol h (step S q true) + vol h (step S q false) = vol (h + 1) S := by
  have hd_t : Disjoint (S.spent.filter (fun k => truth q k = true))
      (S.fresh.filter (fun k => truth q k ≠ true)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact Finset.disjoint_left.mp hd h2.1 h1.1
  have hd_f : Disjoint (S.spent.filter (fun k => truth q k = false))
      (S.fresh.filter (fun k => truth q k ≠ false)) := by
    rw [Finset.disjoint_left]
    intro k h1 h2
    simp only [Finset.mem_filter] at h1 h2
    exact Finset.disjoint_left.mp hd h2.1 h1.1
  have hft : (S.fresh.filter (fun k => truth q k = true)).card +
      (S.fresh.filter (fun k => truth q k = false)).card = S.fresh.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S.fresh)
      (p := fun k => truth q k = true)
    have heq : S.fresh.filter (fun k => ¬ truth q k = true) =
        S.fresh.filter (fun k => truth q k = false) := by
      congr 1; ext k; cases truth q k <;> simp
    rw [← heq]
    exact h1
  have hst : (S.spent.filter (fun k => truth q k = true)).card +
      (S.spent.filter (fun k => truth q k = false)).card = S.spent.card := by
    have h1 := Finset.card_filter_add_card_filter_not (s := S.spent)
      (p := fun k => truth q k = true)
    have heq : S.spent.filter (fun k => ¬ truth q k = true) =
        S.spent.filter (fun k => truth q k = false) := by
      congr 1; ext k; cases truth q k <;> simp
    rw [← heq]
    exact h1
  have hnt : S.fresh.filter (fun k => truth q k ≠ true) =
      S.fresh.filter (fun k => truth q k = false) := by
    congr 1; ext k; cases truth q k <;> simp
  have hnf : S.fresh.filter (fun k => truth q k ≠ false) =
      S.fresh.filter (fun k => truth q k = true) := by
    congr 1; ext k; cases truth q k <;> simp
  simp only [vol, step]
  rw [Finset.card_union_of_disjoint hd_t, Finset.card_union_of_disjoint hd_f, hnt, hnf, ← hft, ← hst]
  ring

lemma add_two_le_two_pow_succ (h : ℕ) : h + 2 ≤ 2 ^ (h + 1) := by
  induction h with
  | zero => decide
  | succ h ih =>
    have : 2 ^ (h + 2) = 2 * 2 ^ (h + 1) := by ring
    omega

lemma vol_le_pow {n : ℕ} (h : ℕ) (S : State n) (hd : Disjoint S.fresh S.spent)
    (hw : win h S = true) : vol h S ≤ 2 ^ h := by
  induction h generalizing S with
  | zero =>
    simp only [win, decide_eq_true_eq] at hw
    simp only [vol, viable, Finset.card_union_of_disjoint hd] at hw ⊢
    simpa using hw
  | succ h ih =>
    simp only [win, Bool.or_eq_true, decide_eq_true_eq] at hw
    rcases hw with hc | ⟨q, _, ht, hf⟩
    · simp only [viable, Finset.card_union_of_disjoint hd] at hc
      simp only [vol]
      have hpow : h + 1 + 1 ≤ 2 ^ (h + 1) := add_two_le_two_pow_succ h
      have h1 : S.fresh.card * (h + 1 + 1) + S.spent.card ≤ (S.fresh.card + S.spent.card) * (h + 1 + 1) := by
        nlinarith
      have h2 : (S.fresh.card + S.spent.card) * (h + 1 + 1) ≤ 1 * (h + 1 + 1) :=
        Nat.mul_le_mul_right (h + 1 + 1) hc
      omega
    · have hadd := vol_step_add h hd q
      have h1 := ih (step S q true) (disjoint_step hd q true) ht
      have h2 := ih (step S q false) (disjoint_step hd q false) hf
      have hpow : 2 ^ (h + 1) = 2 ^ h + 2 ^ h := by ring
      omega

lemma volume_bound_initial (n h : ℕ) (hw : win h (initial n) = true) :
    (h + 1) * n ≤ 2 ^ h := by
  have hd : Disjoint (initial n).fresh (initial n).spent := by simp [initial]
  have hv := vol_le_pow h (initial n) hd hw
  simp only [vol, initial, Finset.card_univ, Fintype.card_fin, Finset.card_empty, add_zero] at hv
  simpa [Nat.mul_comm] using hv

-- Properties of binary representation
def ofBits : List Bool → ℕ
  | [] => 0
  | b :: bs => (if b then 1 else 0) + 2 * ofBits bs

lemma ofBits_bits (m : ℕ) : ofBits m.bits = m := by
  induction m using Nat.binaryRec' with
  | zero => simp [ofBits, Nat.zero_bits]
  | bit b k h ih =>
    rw [Nat.bits_append_bit k b h, ofBits, ih]
    cases b <;> simp [Nat.bit] <;> omega

lemma bits_injective : Function.Injective Nat.bits := by
  intro a b hab
  have := congrArg ofBits hab
  simpa [ofBits_bits] using this

lemma binary_injective {n : ℕ} : Function.Injective (@binary n) := by
  intro a b hab
  have h1 : (a.val + 1).bits = (b.val + 1).bits := List.reverse_injective hab
  have h2 : a.val + 1 = b.val + 1 := bits_injective h1
  exact Fin.ext (by omega)

lemma bits_eq_append_true (m : ℕ) (hm : m ≠ 0) : ∃ l, m.bits = l ++ [true] := by
  induction m using Nat.binaryRec' with
  | zero => contradiction
  | bit b k h ih =>
    rw [Nat.bits_append_bit k b h]
    by_cases hk : k = 0
    · subst hk
      have hb : b = true := h rfl
      subst hb
      exact ⟨[], by simp [Nat.zero_bits]⟩
    · obtain ⟨l, hl⟩ := ih hk
      exact ⟨b :: l, by simp [hl]⟩

lemma true_infix_binary {n : ℕ} (k : Candidate n) : [true] <:+: binary k := by
  obtain ⟨l, hl⟩ := bits_eq_append_true (k.val + 1) (Nat.succ_ne_zero _)
  refine ⟨[], l.reverse, ?_⟩
  simp [binary, hl]

lemma bits_length_le_log2_succ (m : ℕ) : m.bits.length ≤ m.log2 + 1 := by
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases hm0 : m = 0
    · subst hm0; simp [Nat.zero_bits]
    · by_cases hm1 : m = 1
      · subst hm1; simp [Nat.one_bits]
      · have hm2 : 2 ≤ m := by omega
        have hlt : m / 2 < m := Nat.div_lt_self (by omega) (by omega)
        have hdiv : (m / 2).bits.length ≤ (m / 2).log2 + 1 := ih (m / 2) hlt
        have hlog : m.log2 = (m / 2).log2 + 1 := by
          rw [Nat.log2_def]
          simp [hm2]
        have hblen : m.bits.length = (m / 2).bits.length + 1 := by
          have hdiv2 : m.div2 = m / 2 := Nat.div2_val m
          have htail := Nat.div2_bits_eq_tail m
          rw [hdiv2] at htail
          have hne : m.bits ≠ [] := by
            obtain ⟨l, hl⟩ := bits_eq_append_true m hm0
            rw [hl]
            simp
          cases hmb : m.bits with
          | nil => exact absurd hmb hne
          | cons b bs =>
            rw [hmb] at htail
            simp [htail]
        omega

lemma log2_mono {a b : ℕ} (h : a ≤ b) : a.log2 ≤ b.log2 := by
  induction b using Nat.strongRecOn generalizing a with
  | ind b ih =>
    by_cases ha2 : 2 ≤ a
    · have hb2 : 2 ≤ b := by omega
      have h1 : a.log2 = (a / 2).log2 + 1 := by rw [Nat.log2_def]; simp [ha2]
      have h2 : b.log2 = (b / 2).log2 + 1 := by rw [Nat.log2_def]; simp [hb2]
      have := ih (b / 2) (Nat.div_lt_self (by omega) (by omega)) (Nat.div_le_div_right h)
      omega
    · have ha : a.log2 = 0 := by
        rw [Nat.log2_def]
        simp [ha2]
      omega

lemma binary_length_le {n : ℕ} (k : Candidate n) : (binary k).length ≤ n.log2 + 1 := by
  simp only [binary, List.length_reverse]
  have h1 := bits_length_le_log2_succ (k.val + 1)
  have h2 : (k.val + 1).log2 ≤ n.log2 := log2_mono k.isLt
  omega

-- 3*(n-1) upper bound
lemma exists_separating_max {n : ℕ} (A : Finset (Candidate n)) (hA : A.Nonempty) :
    ∃ k ∈ A, ∀ k' ∈ A, truth (binary k) k' = true ↔ k' = k := by
  obtain ⟨k, hkA, hkmax⟩ := Finset.exists_max_image A (fun x => (binary x).length) hA
  refine ⟨k, hkA, fun k' hk'A => ?_⟩
  constructor
  · intro ht
    simp only [truth, decide_eq_true_eq] at ht
    have hle1 : (binary k).length ≤ (binary k').length := ht.length_le
    have hle2 : (binary k').length ≤ (binary k).length := hkmax k' hk'A
    have heqlen : (binary k).length = (binary k').length := le_antisymm hle1 hle2
    rcases ht with ⟨s, t, hst⟩
    have hstlen : s.length + (binary k).length + t.length = (binary k').length := by
      have := congrArg List.length hst
      simp only [List.length_append] at this
      omega
    have hs0 : s = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hs0; subst ht0
    simp only [List.nil_append, List.append_nil] at hst
    exact (binary_injective hst).symm
  · intro heq
    subst heq
    simp [truth]

lemma win_of_fresh_empty {n : ℕ} :
    ∀ (m : ℕ) (S : State n), S.fresh = ∅ → S.spent.card = m → win (m - 1) S = true := by
  intro m
  induction m with
  | zero =>
    intro S hf hcard
    apply win_of_card_le_one
    simp [viable, hf, hcard]
  | succ m ih =>
    intro S hf hcard
    cases m with
    | zero =>
      apply win_of_card_le_one
      simp [viable, hf, hcard]
    | succ m =>
      have hne : S.spent.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨k, hkS, hsep⟩ := exists_separating_max S.spent hne
      rw [win_iff_exists_tree]
      have hT : win m (step S (binary k) true) = true := by
        apply win_of_card_le_one
        have hsub : viable (step S (binary k) true) ⊆ {k} := by
          intro x hx
          simp only [viable, step, hf, Finset.filter_empty, Finset.empty_union,
            Finset.union_empty, Finset.mem_filter] at hx
          rw [Finset.mem_singleton]
          exact (hsep x hx.1).mp hx.2
        exact (Finset.card_le_card hsub).trans (by simp)
      have hF : win m (step S (binary k) false) = true := by
        have hsf : (step S (binary k) false).fresh = ∅ := by simp [step, hf]
        have hss : (step S (binary k) false).spent = S.spent.erase k := by
          ext x
          simp only [step, hf, Finset.filter_empty, Finset.union_empty, Finset.mem_filter,
            Finset.mem_erase]
          constructor
          · rintro ⟨hx, htf⟩
            refine ⟨?_, hx⟩
            intro hxk
            subst hxk
            have := (hsep x hx).mpr rfl
            rw [this] at htf
            cases htf
          · rintro ⟨hne', hx⟩
            refine ⟨hx, ?_⟩
            cases htx : truth (binary k) x
            · rfl
            · exact absurd ((hsep x hx).mp htx) hne'
        have hcard' : (step S (binary k) false).spent.card = m + 1 := by
          rw [hss, Finset.card_erase_of_mem hkS, hcard]
          omega
        exact ih (step S (binary k) false) hsf hcard'
      rw [win_iff_exists_tree] at hT hF
      obtain ⟨Ty, hTy, hwy⟩ := hT
      obtain ⟨Tz, hTz, hwz⟩ := hF
      refine ⟨.ask (binary k) Ty Tz, ?_, (wins_ask_iff S (binary k) Ty Tz).mpr ⟨hwy, hwz⟩⟩
      simp only [OMA.S_mo_339662.Tree.height]
      omega

lemma win_ask_step {n h : ℕ} (S : State n) (q : Word)
    (ht : win h (step S q true) = true) (hf : win h (step S q false) = true) :
    win (h + 1) S = true := by
  rw [win_iff_exists_tree] at ht hf ⊢
  obtain ⟨Ty, hTy, hwy⟩ := ht
  obtain ⟨Tz, hTz, hwz⟩ := hf
  refine ⟨.ask q Ty Tz, ?_, (wins_ask_iff S q Ty Tz).mpr ⟨hwy, hwz⟩⟩
  simp only [OMA.S_mo_339662.Tree.height]
  omega

lemma win_of_spent_empty {n : ℕ} :
    ∀ (m : ℕ) (S : State n), S.spent = ∅ → S.fresh.card = m →
      win (3 * (m - 1)) S = true := by
  intro m
  induction m with
  | zero =>
    intro S hp hcard
    apply win_of_card_le_one
    simp [viable, hp, hcard]
  | succ m ih =>
    intro S hp hcard
    cases m with
    | zero =>
      apply win_of_card_le_one
      simp [viable, hp, hcard]
    | succ m =>
      have hne : S.fresh.Nonempty := Finset.card_pos.mp (by omega)
      obtain ⟨k, hkS, hsep⟩ := exists_separating_max S.fresh hne
      set q := binary k
      have hcard_eq : 3 * (m + 1 + 1 - 1) = 3 * m + 3 := by omega
      rw [hcard_eq]
      -- Ask q three times
      apply win_ask_step S q
      · -- First answer: true
        apply win_ask_step _ q
        · -- TT
          apply win_ask_step _ q
          · -- TTT: viable ⊆ {k}
            apply win_of_card_le_one
            have hsub : viable (step (step (step S q true) q true) q true) ⊆ {k} := by
              intro x hx
              simp only [viable, step, hp, Finset.filter_empty, Finset.empty_union,
                Finset.mem_union, Finset.mem_filter] at hx
              rw [Finset.mem_singleton]
              cases htx : truth q x <;> simp [htx] at hx
              exact (hsep x hx).mp htx
            exact (Finset.card_le_card hsub).trans (by simp)
          · -- TTF: viable ⊆ {k}
            apply win_of_card_le_one
            have hsub : viable (step (step (step S q true) q true) q false) ⊆ {k} := by
              intro x hx
              simp only [viable, step, hp, Finset.filter_empty, Finset.empty_union,
                Finset.mem_union, Finset.mem_filter] at hx
              rw [Finset.mem_singleton]
              cases htx : truth q x <;> simp [htx] at hx
              exact (hsep x hx).mp htx
            exact (Finset.card_le_card hsub).trans (by simp)
        · -- TF
          apply win_ask_step _ q
          · -- TFT: viable ⊆ {k}
            apply win_of_card_le_one
            have hsub : viable (step (step (step S q true) q false) q true) ⊆ {k} := by
              intro x hx
              simp only [viable, step, hp, Finset.filter_empty, Finset.empty_union,
                Finset.mem_union, Finset.mem_filter] at hx
              rw [Finset.mem_singleton]
              rcases hx with ⟨⟨⟨hxS, h1⟩, _⟩, _⟩ | ⟨⟨⟨hxS, _⟩, h2⟩ | ⟨⟨hxS, h1⟩, _⟩, h3⟩ | ⟨⟨⟨hxS, h1⟩, _⟩, _⟩
              · exact (hsep x hxS).mp h1
              · exact (hsep x hxS).mp h3
              · exact (hsep x hxS).mp h1
              · exact (hsep x hxS).mp h1
            exact (Finset.card_le_card hsub).trans (by simp)
          · -- TFF: fresh = ∅, spent ⊆ S.fresh.erase k
            have hS' := step (step (step S q true) q false) q false
            have hfr : (step (step (step S q true) q false) q false).fresh = ∅ := by
              ext x
              simp only [step, Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨⟨⟨_, h1⟩, h2⟩, _⟩
              rw [h1] at h2
              cases h2
            have hsub : (step (step (step S q true) q false) q false).spent ⊆ S.fresh.erase k := by
              intro x hx
              simp only [step, hp, Finset.filter_empty, Finset.empty_union,
                Finset.mem_union, Finset.mem_filter] at hx
              rw [Finset.mem_erase]
              rcases hx with ⟨⟨⟨hxS, hne1⟩, h2⟩ | ⟨⟨hxS, h1⟩, hne2⟩, h3⟩ | ⟨⟨⟨hxS, h1⟩, h2⟩, _⟩
              · refine ⟨?_, hxS⟩
                intro hxk; subst hxk
                have := (hsep x hxS).mpr rfl
                exact hne1 this
              · rw [h1] at h3; cases h3
              · rw [h1] at h2; cases h2
            have hcard' : (step (step (step S q true) q false) q false).spent.card ≤ m + 1 := by
              have := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hkS, hcard] at this
              omega
            have hw1 := win_of_fresh_empty _ _ hfr rfl
            exact win_mono (by omega) hw1
      · -- First answer: false
        apply win_ask_step _ q
        · -- FT
          apply win_ask_step _ q
          · -- FTT: viable ⊆ {k}
            apply win_of_card_le_one
            have hsub : viable (step (step (step S q false) q true) q true) ⊆ {k} := by
              intro x hx
              simp only [viable, step, hp, Finset.filter_empty, Finset.empty_union,
                Finset.mem_union, Finset.mem_filter] at hx
              rw [Finset.mem_singleton]
              rcases hx with ⟨⟨⟨hxS, _⟩, h2⟩, _⟩ | ⟨⟨⟨hxS, _⟩, h2⟩ | ⟨⟨hxS, _⟩, h2⟩, h3⟩ | ⟨⟨⟨hxS, _⟩, h2⟩, _⟩
              · exact (hsep x hxS).mp h2
              · exact (hsep x hxS).mp h3
              · exact (hsep x hxS).mp h3
              · exact (hsep x hxS).mp h2
            exact (Finset.card_le_card hsub).trans (by simp)
          · -- FTF: fresh = ∅, spent ⊆ S.fresh.erase k
            have hfr : (step (step (step S q false) q true) q false).fresh = ∅ := by
              ext x
              simp only [step, Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨⟨⟨_, h1⟩, h2⟩, _⟩
              rw [h1] at h2
              cases h2
            have hsub : (step (step (step S q false) q true) q false).spent ⊆ S.fresh.erase k := by
              intro x hx
              simp only [step, hp, Finset.filter_empty, Finset.empty_union,
                Finset.mem_union, Finset.mem_filter] at hx
              rw [Finset.mem_erase]
              rcases hx with ⟨⟨⟨hxS, hne1⟩, h2⟩ | ⟨⟨hxS, h1⟩, hne2⟩, h3⟩ | ⟨⟨⟨hxS, h1⟩, h2⟩, _⟩
              · rw [h2] at h3; cases h3
              · refine ⟨?_, hxS⟩
                intro hxk; subst hxk
                have := (hsep x hxS).mpr rfl
                rw [this] at h1; cases h1
              · rw [h1] at h2; cases h2
            have hcard' : (step (step (step S q false) q true) q false).spent.card ≤ m + 1 := by
              have := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hkS, hcard] at this
              omega
            have hw1 := win_of_fresh_empty _ _ hfr rfl
            exact win_mono (by omega) hw1
        · -- FF
          apply win_ask_step _ q
          · -- FFT: fresh = ∅, spent ⊆ S.fresh.erase k
            have hfr : (step (step (step S q false) q false) q true).fresh = ∅ := by
              ext x
              simp only [step, Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro ⟨⟨⟨_, h1⟩, _⟩, h3⟩
              rw [h1] at h3
              cases h3
            have hsub : (step (step (step S q false) q false) q true).spent ⊆ S.fresh.erase k := by
              intro x hx
              simp only [step, hp, Finset.filter_empty, Finset.empty_union,
                Finset.mem_union, Finset.mem_filter] at hx
              rw [Finset.mem_erase]
              rcases hx with ⟨⟨⟨hxS, hne1⟩, h2⟩ | ⟨⟨hxS, h1⟩, hne2⟩, h3⟩ | ⟨⟨⟨hxS, h1⟩, _⟩, _⟩
              · rw [h2] at h3; cases h3
              · rw [h1] at h3; cases h3
              · refine ⟨?_, hxS⟩
                intro hxk; subst hxk
                have := (hsep x hxS).mpr rfl
                rw [this] at h1; cases h1
            have hcard' : (step (step (step S q false) q false) q true).spent.card ≤ m + 1 := by
              have := Finset.card_le_card hsub
              rw [Finset.card_erase_of_mem hkS, hcard] at this
              omega
            have hw1 := win_of_fresh_empty _ _ hfr rfl
            exact win_mono (by omega) hw1
          · -- FFF: spent = ∅, fresh = S.fresh.erase k
            have hsp : (step (step (step S q false) q false) q false).spent = ∅ := by
              ext x
              simp only [step, hp, Finset.filter_empty, Finset.empty_union,
                Finset.mem_union, Finset.mem_filter, Finset.notMem_empty, iff_false]
              rintro (⟨⟨⟨_, hne⟩, h2⟩ | ⟨⟨_, h1⟩, hne⟩, _⟩ | ⟨⟨⟨_, h1⟩, _⟩, hne⟩)
              · exact hne h2
              · exact hne h1
              · exact hne h1
            have hfr : (step (step (step S q false) q false) q false).fresh = S.fresh.erase k := by
              ext x
              simp only [step, Finset.mem_filter, Finset.mem_erase]
              constructor
              · rintro ⟨⟨⟨hxS, h1⟩, _⟩, _⟩
                refine ⟨?_, hxS⟩
                intro hxk; subst hxk
                have := (hsep x hxS).mpr rfl
                rw [this] at h1; cases h1
              · rintro ⟨hne', hxS⟩
                have htf : truth q x = false := by
                  cases htx : truth q x
                  · rfl
                  · exact absurd ((hsep x hxS).mp htx) hne'
                exact ⟨⟨⟨hxS, htf⟩, htf⟩, htf⟩
            have hcard' : (step (step (step S q false) q false) q false).fresh.card = m + 1 := by
              rw [hfr, Finset.card_erase_of_mem hkS, hcard]
              omega
            exact ih _ hsp hcard'

lemma win_linear_initial (n : ℕ) : win (3 * (n - 1)) (initial n) = true := by
  exact win_of_spent_empty n (initial n) rfl (by simp [initial])

-- O(log n) upper bound: win (4 * n.log2 + 5) (initial n) = true
def findCand (n : ℕ) (w : Word) : Option (Candidate n) :=
  (List.finRange n).find? (fun k => decide (binary k = w))

lemma findCand_binary {n : ℕ} (k : Candidate n) : findCand n (binary k) = some k := by
  unfold findCand
  have hmem : k ∈ List.finRange n := List.mem_finRange k
  generalize List.finRange n = l at hmem
  induction l with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.find?_cons]
    by_cases hbx : binary x = binary k
    · have hxk : x = k := binary_injective hbx
      subst hxk
      simp
    · simp only [hbx, decide_false]
      rw [List.mem_cons] at hmem
      rcases hmem with rfl | hmem'
      · exact absurd rfl hbx
      · exact ih hmem'

def extendLeft (n : ℕ) : ℕ → Word → Tree n
  | 0, w => .leaf (findCand n w)
  | d + 1, w =>
    .ask (false :: w) (extendLeft n d (false :: w))
      (.ask (true :: w) (extendLeft n d (true :: w)) (.leaf (findCand n w)))

def extendRight (n : ℕ) : ℕ → Word → Tree n
  | 0, w => .leaf (findCand n w)
  | d + 1, w =>
    .ask (w ++ [false]) (extendRight n d (w ++ [false]))
      (.ask (w ++ [true]) (extendRight n d (w ++ [true])) (extendLeft n (d + 1) w))

lemma height_extendLeft (n d : ℕ) (w : Word) : (extendLeft n d w).height ≤ 2 * d := by
  induction d generalizing w with
  | zero => simp [extendLeft, OMA.S_mo_339662.Tree.height]
  | succ d ih =>
    simp only [extendLeft, OMA.S_mo_339662.Tree.height]
    have h1 := ih (false :: w)
    have h2 := ih (true :: w)
    omega

lemma height_extendRight (n d : ℕ) (w : Word) : (extendRight n d w).height ≤ 2 * d + 2 := by
  induction d generalizing w with
  | zero => simp [extendRight, OMA.S_mo_339662.Tree.height]
  | succ d ih =>
    simp only [extendRight, OMA.S_mo_339662.Tree.height]
    have h1 := ih (w ++ [false])
    have h2 := ih (w ++ [true])
    have h3 := height_extendLeft n (d + 1) w
    omega

lemma suffix_of_infix_no_right {w s : Word} (hinf : w <:+: s)
    (hnoF : ¬ (w ++ [false] <:+: s)) (hnoT : ¬ (w ++ [true] <:+: s)) :
    w <:+ s := by
  rcases hinf with ⟨p, t, hpt⟩
  cases t with
  | nil =>
    exact ⟨p, by simpa using hpt⟩
  | cons b t' =>
    exfalso
    have hwb : w ++ [b] <:+: s := ⟨p, t', by simpa [List.append_assoc] using hpt⟩
    cases b
    · exact hnoF hwb
    · exact hnoT hwb

lemma no_right_cons {w s : Word} (b c : Bool) (hno : ¬ (w ++ [c] <:+: s)) :
    ¬ ((b :: w) ++ [c] <:+: s) := by
  intro hinf
  rcases hinf with ⟨p, t, hpt⟩
  apply hno
  refine ⟨p ++ [b], t, ?_⟩
  simpa [List.append_assoc] using hpt

lemma eq_of_suffix_no_left {w s : Word} (hsuf : w <:+ s)
    (hnoF : ¬ (false :: w <:+: s)) (hnoT : ¬ (true :: w <:+: s)) :
    w = s := by
  rcases hsuf with ⟨p, hp⟩
  cases hpr : p.reverse with
  | nil =>
    have hp0 : p = [] := by simpa using congrArg List.reverse hpr
    subst hp0
    simpa using hp
  | cons b pr' =>
    exfalso
    have hp' : p = pr'.reverse ++ [b] := by
      have := congrArg List.reverse hpr
      simpa using this
    have hbw : b :: w <:+: s := ⟨pr'.reverse, [], by simpa [hp', List.append_assoc] using hp⟩
    cases b
    · exact hnoF hbw
    · exact hnoT hbw

lemma extendLeft_correct {n : ℕ} (k : Candidate n) (d : ℕ) (w : Word)
    (hsuf : w <:+ binary k)
    (hnoF : ¬ (w ++ [false] <:+: binary k))
    (hnoT : ¬ (w ++ [true] <:+: binary k))
    (hlen : (binary k).length ≤ w.length + d)
    {r : Replies} {a : Option (Candidate n)}
    (hp : Play (extendLeft n d w) r a) (he : errors k r = 0) :
    a = some k := by
  induction d generalizing w r with
  | zero =>
    cases hp
    rcases hsuf with ⟨p, hp'⟩
    have hplen : p.length + w.length = (binary k).length := by
      have := congrArg List.length hp'
      simpa [List.length_append] using this
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp0
    simp only [List.nil_append] at hp'
    rw [hp', findCand_binary]
  | succ d ih =>
    simp only [extendLeft] at hp
    cases hp with
    | yes hp' =>
      simp only [errors, Nat.add_eq_zero_iff] at he
      have htf : truth (false :: w) k = true := by
        by_contra h
        simp [h] at he
      have hinf : false :: w <:+: binary k := by simpa [truth] using htf
      have hnoF' := no_right_cons false false hnoF
      have hnoT' := no_right_cons false true hnoT
      have hsuf' := suffix_of_infix_no_right hinf hnoF' hnoT'
      exact ih (false :: w) hsuf' hnoF' hnoT' (by simp; omega) hp' he.2
    | no hp1 =>
      simp only [errors, Nat.add_eq_zero_iff] at he
      have hnf : truth (false :: w) k = false := by
        by_contra h
        simp [h] at he
      have hnoLF : ¬ (false :: w <:+: binary k) := by simpa [truth] using hnf
      cases hp1 with
      | yes hp' =>
        have he2 := he.2
        simp only [errors, Nat.add_eq_zero_iff] at he2
        have htt : truth (true :: w) k = true := by
          by_contra h
          simp [h] at he2
        have hinf : true :: w <:+: binary k := by simpa [truth] using htt
        have hnoF' := no_right_cons true false hnoF
        have hnoT' := no_right_cons true true hnoT
        have hsuf' := suffix_of_infix_no_right hinf hnoF' hnoT'
        exact ih (true :: w) hsuf' hnoF' hnoT' (by simp; omega) hp' he2.2
      | no hp2 =>
        have he2 := he.2
        simp only [errors, Nat.add_eq_zero_iff] at he2
        have hnt : truth (true :: w) k = false := by
          by_contra h
          simp [h] at he2
        have hnoLT : ¬ (true :: w <:+: binary k) := by simpa [truth] using hnt
        cases hp2
        have hweq := eq_of_suffix_no_left hsuf hnoLF hnoLT
        rw [hweq, findCand_binary]

lemma extendRight_correct {n : ℕ} (k : Candidate n) (d : ℕ) (w : Word)
    (hinf : w <:+: binary k)
    (hlen : (binary k).length ≤ w.length + d)
    {r : Replies} {a : Option (Candidate n)}
    (hp : Play (extendRight n d w) r a) (he : errors k r = 0) :
    a = some k := by
  induction d generalizing w r with
  | zero =>
    cases hp
    rcases hinf with ⟨p, t, hpt⟩
    have hptlen : p.length + w.length + t.length = (binary k).length := by
      have := congrArg List.length hpt
      simp only [List.length_append] at this
      omega
    have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
    have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst hp0; subst ht0
    simp only [List.nil_append, List.append_nil] at hpt
    rw [hpt, findCand_binary]
  | succ d ih =>
    simp only [extendRight] at hp
    cases hp with
    | yes hp' =>
      simp only [errors, Nat.add_eq_zero_iff] at he
      have htf : truth (w ++ [false]) k = true := by
        by_contra h
        simp [h] at he
      have hinf' : w ++ [false] <:+: binary k := by simpa [truth] using htf
      exact ih (w ++ [false]) hinf' (by simp; omega) hp' he.2
    | no hp1 =>
      simp only [errors, Nat.add_eq_zero_iff] at he
      have hnf : truth (w ++ [false]) k = false := by
        by_contra h
        simp [h] at he
      have hnoF : ¬ (w ++ [false] <:+: binary k) := by simpa [truth] using hnf
      cases hp1 with
      | yes hp' =>
        have he2 := he.2
        simp only [errors, Nat.add_eq_zero_iff] at he2
        have htt : truth (w ++ [true]) k = true := by
          by_contra h
          simp [h] at he2
        have hinf' : w ++ [true] <:+: binary k := by simpa [truth] using htt
        exact ih (w ++ [true]) hinf' (by simp; omega) hp' he2.2
      | no hp2 =>
        have he2 := he.2
        simp only [errors, Nat.add_eq_zero_iff] at he2
        have hnt : truth (w ++ [true]) k = false := by
          by_contra h
          simp [h] at he2
        have hnoT : ¬ (w ++ [true] <:+: binary k) := by simpa [truth] using hnt
        have hsuf := suffix_of_infix_no_right hinf hnoF hnoT
        exact extendLeft_correct k (d + 1) w hsuf hnoF hnoT hlen hp2 he2.2

def bindTree {n : ℕ} : Tree n → (Option (Candidate n) → Tree n) → Tree n
  | .leaf a, f => f a
  | .ask q y z, f => .ask q (bindTree y f) (bindTree z f)

lemma height_bindTree {n : ℕ} (T : Tree n) (f : Option (Candidate n) → Tree n) (B : ℕ)
    (hf : ∀ a, (f a).height ≤ B) :
    (bindTree T f).height ≤ T.height + B := by
  induction T with
  | leaf a =>
    simpa [bindTree, OMA.S_mo_339662.Tree.height] using hf a
  | ask q y z ihy ihz =>
    simp only [bindTree, OMA.S_mo_339662.Tree.height]
    omega

lemma play_bindTree {n : ℕ} (T : Tree n) (f : Option (Candidate n) → Tree n)
    {r : Replies} {b : Option (Candidate n)} (hp : Play (bindTree T f) r b) :
    ∃ r₁ r₂ a, r = r₁ ++ r₂ ∧ Play T r₁ a ∧ Play (f a) r₂ b := by
  induction T generalizing r with
  | leaf a =>
    exact ⟨[], r, a, rfl, Play.leaf a, hp⟩
  | ask q y z ihy ihz =>
    simp only [bindTree] at hp
    cases hp with
    | yes hp' =>
      obtain ⟨r₁, r₂, a, hr, h1, h2⟩ := ihy hp'
      exact ⟨(q, true) :: r₁, r₂, a, by simp [hr], Play.yes h1, h2⟩
    | no hp' =>
      obtain ⟨r₁, r₂, a, hr, h1, h2⟩ := ihz hp'
      exact ⟨(q, false) :: r₁, r₂, a, by simp [hr], Play.no h1, h2⟩

def resolvePair {n : ℕ} (a1 a2 : Option (Candidate n)) : Tree n :=
  match a1, a2 with
  | some k1, some k2 =>
    if k1 = k2 then .leaf (some k1)
    else if (binary k2).length ≤ (binary k1).length then
      .ask (binary k1) (.leaf (some k1)) (.leaf (some k2))
    else
      .ask (binary k2) (.leaf (some k2)) (.leaf (some k1))
  | some k1, none => .leaf (some k1)
  | none, some k2 => .leaf (some k2)
  | none, none => .leaf none

lemma height_resolvePair {n : ℕ} (a1 a2 : Option (Candidate n)) :
    (resolvePair a1 a2).height ≤ 1 := by
  cases a1 <;> cases a2 <;> simp [resolvePair, OMA.S_mo_339662.Tree.height]
  split_ifs <;> simp [OMA.S_mo_339662.Tree.height]

lemma truth_longer_ne {n : ℕ} {k1 k2 : Candidate n} (hne : k1 ≠ k2)
    (hlen : (binary k2).length ≤ (binary k1).length) :
    truth (binary k1) k2 = false := by
  simp only [truth, decide_eq_false_iff_not]
  intro hinf
  have hle2 := hinf.length_le
  rcases hinf with ⟨p, t, hpt⟩
  have hptlen : p.length + (binary k1).length + t.length = (binary k2).length := by
    have := congrArg List.length hpt
    simp only [List.length_append] at this
    omega
  have hp0 : p = [] := List.eq_nil_of_length_eq_zero (by omega)
  have ht0 : t = [] := List.eq_nil_of_length_eq_zero (by omega)
  subst hp0; subst ht0
  simp only [List.nil_append, List.append_nil] at hpt
  exact hne (binary_injective hpt)

lemma resolvePair_correct_left {n : ℕ} (k : Candidate n) (a2 : Option (Candidate n))
    {r : Replies} {b : Option (Candidate n)}
    (hp : Play (resolvePair (some k) a2) r b) (he : errors k r = 0) :
    b = some k := by
  cases a2 with
  | none =>
    cases hp; rfl
  | some k2 =>
    simp only [resolvePair] at hp
    by_cases hkk : k = k2
    · simp only [hkk, ↓reduceIte] at hp
      cases hp
      simp [hkk]
    · simp only [hkk, ↓reduceIte] at hp
      by_cases hlen : (binary k2).length ≤ (binary k).length
      · simp only [hlen, ↓reduceIte] at hp
        cases hp with
        | yes hp' => cases hp'; rfl
        | no hp' =>
          cases hp'
          simp [errors, truth] at he
      · simp only [hlen, ↓reduceIte] at hp
        have hlen' : (binary k).length ≤ (binary k2).length := by omega
        have htf := truth_longer_ne (Ne.symm hkk) hlen'
        cases hp with
        | yes hp' =>
          cases hp'
          simp [errors, htf] at he
        | no hp' => cases hp'; rfl

lemma resolvePair_correct_right {n : ℕ} (a1 : Option (Candidate n)) (k : Candidate n)
    {r : Replies} {b : Option (Candidate n)}
    (hp : Play (resolvePair a1 (some k)) r b) (he : errors k r = 0) :
    b = some k := by
  cases a1 with
  | none =>
    cases hp; rfl
  | some k1 =>
    simp only [resolvePair] at hp
    by_cases hkk : k1 = k
    · simp only [hkk, ↓reduceIte] at hp
      cases hp; rfl
    · simp only [hkk, ↓reduceIte] at hp
      by_cases hlen : (binary k).length ≤ (binary k1).length
      · simp only [hlen, ↓reduceIte] at hp
        have htf := truth_longer_ne hkk hlen
        cases hp with
        | yes hp' =>
          cases hp'
          simp [errors, htf] at he
        | no hp' => cases hp'; rfl
      · simp only [hlen, ↓reduceIte] at hp
        cases hp with
        | yes hp' => cases hp'; rfl
        | no hp' =>
          cases hp'
          simp [errors, truth] at he

def fullTree (n : ℕ) : Tree n :=
  let R := extendRight n n.log2 [true]
  bindTree R (fun a1 => bindTree R (fun a2 => resolvePair a1 a2))

lemma height_fullTree (n : ℕ) : (fullTree n).height ≤ 4 * n.log2 + 5 := by
  dsimp only [fullTree]
  set R := extendRight n n.log2 [true]
  have hR : R.height ≤ 2 * n.log2 + 2 := height_extendRight n n.log2 [true]
  have hinner : ∀ a1, (bindTree R (fun a2 => resolvePair a1 a2)).height ≤ 2 * n.log2 + 3 := by
    intro a1
    have h1 := height_bindTree R (fun a2 => resolvePair a1 a2) 1 (fun a2 => height_resolvePair a1 a2)
    omega
  have houter := height_bindTree R (fun a1 => bindTree R (fun a2 => resolvePair a1 a2))
    (2 * n.log2 + 3) hinner
  omega

lemma wins_fullTree (n : ℕ) : Wins (initial n) (fullTree n) := by
  intro r b hp k hk
  have he : errors k r ≤ 1 := by
    rcases hk with ⟨_, hle⟩ | ⟨hs, _⟩
    · exact hle
    · simp [initial] at hs
  obtain ⟨r₁, r₂₃, a1, hr1, hp1, hp23⟩ := play_bindTree _ _ hp
  obtain ⟨r₂, r₃, a2, hr2, hp2, hp3⟩ := play_bindTree _ _ hp23
  subst hr1; subst hr2
  rw [errors_append, errors_append] at he
  have hlen : (binary k).length ≤ ([true] : Word).length + n.log2 := by
    have := binary_length_le k
    simp only [List.length_singleton]
    omega
  have hinf := true_infix_binary k
  by_cases he1 : errors k r₁ = 0
  · have ha1 : a1 = some k := extendRight_correct k n.log2 [true] hinf hlen hp1 he1
    subst ha1
    by_cases he2 : errors k r₂ = 0
    · have ha2 : a2 = some k := extendRight_correct k n.log2 [true] hinf hlen hp2 he2
      subst ha2
      simp only [resolvePair, ↓reduceIte] at hp3
      cases hp3; rfl
    · have he3 : errors k r₃ = 0 := by omega
      exact resolvePair_correct_left k a2 hp3 he3
  · have he2 : errors k r₂ = 0 := by omega
    have he3 : errors k r₃ = 0 := by omega
    have ha2 : a2 = some k := extendRight_correct k n.log2 [true] hinf hlen hp2 he2
    subst ha2
    exact resolvePair_correct_right a1 k hp3 he3

lemma win_log_initial (n : ℕ) : win (4 * n.log2 + 5) (initial n) = true := by
  rw [win_iff_exists_tree]
  exact ⟨fullTree n, height_fullTree n, wins_fullTree n⟩

-- Properties of optimal and exactOptimal
lemma optimal_le_iff (n h : ℕ) :
    optimal n ≤ h ↔ ∃ T : Tree n, T.height ≤ h ∧ Wins (initial n) T := by
  rw [← win_iff_exists_tree]
  unfold optimal
  set limit := 3 * (n - 1)
  set choices := (Finset.range (limit + 1)).filter (fun h => win h (initial n) = true)
  have hmem : limit ∈ choices := by
    simp only [choices, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_self _, win_linear_initial n⟩
  have hne : choices.Nonempty := ⟨limit, hmem⟩
  rw [dif_pos hne]
  constructor
  · intro hle
    have hmin_mem : choices.min' hne ∈ choices := Finset.min'_mem choices hne
    simp only [choices, Finset.mem_filter] at hmin_mem
    exact win_mono hle hmin_mem.2
  · intro hw
    by_cases hlim : h ≤ limit
    · have hh : h ∈ choices := by
        simp only [choices, Finset.mem_filter, Finset.mem_range]
        exact ⟨Nat.lt_succ_of_le hlim, hw⟩
      exact Finset.min'_le choices h hh
    · have hmin_le : choices.min' hne ≤ limit := Finset.min'_le choices limit hmem
      exact hmin_le.trans (by omega)

lemma win_optimal (n : ℕ) : win (optimal n) (initial n) = true := by
  rw [win_iff_exists_tree]
  exact (optimal_le_iff n (optimal n)).mp le_rfl

lemma exactOptimal_props (n : ℕ) :
    0 < exactOptimal n ∧ exactOptimal n ≤ 4 * n.log2 + 9 ∧
    exactWin (exactOptimal n) (initial n) = true ∧
    (∀ h, 0 < h → exactWin h (initial n) = true → exactOptimal n ≤ h) := by
  unfold exactOptimal
  set bound := 4 * n.log2 + 9
  set choices := (Finset.range (bound + 1)).filter
    (fun h => 0 < h ∧ exactWin h (initial n) = true)
  have hwin_b : win bound (initial n) = true := win_mono (by omega) (win_log_initial n)
  have hex_b : exactWin bound (initial n) = true := exactWin_of_win hwin_b
  have hmem : bound ∈ choices := by
    simp only [choices, Finset.mem_filter, Finset.mem_range]
    exact ⟨Nat.lt_succ_self _, by omega, hex_b⟩
  have hne : choices.Nonempty := ⟨bound, hmem⟩
  rw [dif_pos hne]
  have hmin_mem : choices.min' hne ∈ choices := Finset.min'_mem choices hne
  simp only [choices, Finset.mem_filter, Finset.mem_range] at hmin_mem
  refine ⟨hmin_mem.2.1, Nat.le_of_lt_succ hmin_mem.1, hmin_mem.2.2, ?_⟩
  intro h hpos hex
  by_cases hle : h ≤ bound
  · have hh : h ∈ choices := by
      simp only [choices, Finset.mem_filter, Finset.mem_range]
      exact ⟨Nat.lt_succ_of_le hle, hpos, hex⟩
    exact Finset.min'_le choices h hh
  · have := Finset.min'_le choices bound hmem
    omega

-- Exact values for n = 3 and n = 4
lemma win_four_initial_three_false : win 4 (initial 3) = false := by
  by_contra h
  have hw : win 4 (initial 3) = true := by
    cases hval : win 4 (initial 3)
    · exact absurd hval h
    · rfl
  rw [win] at hw
  simp only [Bool.or_eq_true, decide_eq_true_eq] at hw
  rcases hw with hc | ⟨q, _, ht, hf⟩
  · have h3 : (viable (initial 3)).card = 3 := by simp [viable, initial]
    omega
  · have hd : Disjoint (initial 3).fresh (initial 3).spent := by simp [initial]
    have hvt := vol_le_pow 3 (step (initial 3) q true) (disjoint_step hd q true) ht
    have hvf := vol_le_pow 3 (step (initial 3) q false) (disjoint_step hd q false) hf
    set m := ((Finset.univ : Finset (Candidate 3)).filter (fun k => truth q k = true)).card
    have hnt : ((Finset.univ : Finset (Candidate 3)).filter (fun k => truth q k ≠ true)).card = 3 - m := by
      have h1 := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Candidate 3))) (p := fun k => truth q k = true)
      simp only [Finset.card_univ, Fintype.card_fin] at h1
      change m + ((Finset.univ : Finset (Candidate 3)).filter (fun k => truth q k ≠ true)).card = 3 at h1
      omega
    have hnf : ((Finset.univ : Finset (Candidate 3)).filter (fun k => truth q k = false)).card = 3 - m := by
      have heq : (Finset.univ : Finset (Candidate 3)).filter (fun k => truth q k = false) =
          (Finset.univ : Finset (Candidate 3)).filter (fun k => truth q k ≠ true) := by
        congr 1; ext k; cases truth q k <;> simp
      rw [heq, hnt]
    have hntf : ((Finset.univ : Finset (Candidate 3)).filter (fun k => truth q k ≠ false)).card = m := by
      have heq : (Finset.univ : Finset (Candidate 3)).filter (fun k => truth q k ≠ false) =
          (Finset.univ : Finset (Candidate 3)).filter (fun k => truth q k = true) := by
        congr 1; ext k; cases truth q k <;> simp
      rw [heq]
    simp only [vol, step, initial, Finset.filter_empty, Finset.empty_union, hnt, hnf, hntf] at hvt hvf
    change m * 4 + (3 - m) ≤ 2 ^ 3 at hvt
    change (3 - m) * 4 + m ≤ 2 ^ 3 at hvf
    omega

def tree4 : Tree 4 :=
  let q0 : Word := [false]
  let q1 : Word := [true, true]
  let q2 : Word := [false, false]
  let t13 : Tree 4 :=
    .ask q2
      (.ask q2 (.ask q2 (.leaf (some 3)) (.leaf (some 3)))
               (.ask q2 (.leaf (some 3)) (.leaf (some 1))))
      (.ask q2 (.ask q2 (.leaf (some 3)) (.leaf (some 1)))
               (.ask q2 (.leaf (some 1)) (.leaf (some 1))))
  let t02 : Tree 4 :=
    .ask q1
      (.ask q1 (.ask q1 (.leaf (some 2)) (.leaf (some 2)))
               (.ask q1 (.leaf (some 2)) (.leaf (some 0))))
      (.ask q1 (.ask q1 (.leaf (some 2)) (.leaf (some 0)))
               (.ask q1 (.leaf (some 0)) (.leaf (some 0))))
  let tAll : Tree 4 :=
    .ask q1 (.leaf (some 2))
      (.ask q2 (.leaf (some 3))
        (.ask q0 (.leaf (some 1)) (.leaf (some 0))))
  .ask q0 (.ask q0 t13 tAll) (.ask q0 tAll t02)

def tree3 : Tree 3 :=
  let q0 : Word := [false]
  let q1 : Word := [true, true]
  let t02 : Tree 3 :=
    .ask q1
      (.ask q1 (.ask q1 (.leaf (some 2)) (.leaf (some 2)))
               (.ask q1 (.leaf (some 2)) (.leaf (some 0))))
      (.ask q1 (.ask q1 (.leaf (some 2)) (.leaf (some 0)))
               (.ask q1 (.leaf (some 0)) (.leaf (some 0))))
  let tAll : Tree 3 :=
    .ask q1 (.leaf (some 2))
      (.ask q0 (.leaf (some 1)) (.leaf (some 0)))
  .ask q0 (.ask q0 (.leaf (some 1)) tAll) (.ask q0 tAll t02)

def checkTree {n : ℕ} : Tree n → State n → Bool
  | .leaf a, S => decide (∀ k ∈ viable S, a = some k)
  | .ask q y z, S => checkTree y (step S q true) && checkTree z (step S q false)

lemma wins_of_checkTree {n : ℕ} (T : Tree n) (S : State n) (h : checkTree T S = true) :
    Wins S T := by
  induction T generalizing S with
  | leaf a =>
    simp only [checkTree, decide_eq_true_eq] at h
    intro r a' hp k hk
    cases hp
    apply h k
    simp only [viable, Finset.mem_union]
    rcases hk with ⟨hf, _⟩ | ⟨hs, _⟩
    · exact Or.inl hf
    · exact Or.inr hs
  | ask q y z ihy ihz =>
    simp only [checkTree, Bool.and_eq_true] at h
    exact (wins_ask_iff S q y z).mpr ⟨ihy _ h.1, ihz _ h.2⟩

lemma wins_tree4 : Wins (initial 4) tree4 :=
  wins_of_checkTree tree4 (initial 4) (by decide)

lemma wins_tree3 : Wins (initial 3) tree3 :=
  wins_of_checkTree tree3 (initial 3) (by decide)

lemma optimal_three : optimal 3 = 5 := by
  have hle : optimal 3 ≤ 5 := by
    rw [optimal_le_iff]
    exact ⟨tree3, by decide, wins_tree3⟩
  have hge : 5 ≤ optimal 3 := by
    by_contra hlt
    have h4 : optimal 3 ≤ 4 := by omega
    have hw := win_mono h4 (win_optimal 3)
    rw [win_four_initial_three_false] at hw
    cases hw
  omega

lemma optimal_four : optimal 4 = 5 := by
  have hle : optimal 4 ≤ 5 := by
    rw [optimal_le_iff]
    exact ⟨tree4, by decide, wins_tree4⟩
  have hge : 5 ≤ optimal 4 := by
    by_contra hlt
    have h4 : optimal 4 ≤ 4 := by omega
    have hw := win_mono h4 (win_optimal 4)
    have hvol := volume_bound_initial 4 4 hw
    omega
  omega

end OMA.P_mo_339662

theorem OMA.solution : type_of% @OMA.S_mo_339662.main := by
  refine ⟨?_, ?_, ?_, OMA.P_mo_339662.optimal_three, OMA.P_mo_339662.optimal_four⟩
  · intro n h S
    refine ⟨OMA.P_mo_339662.win_iff_exists_tree n h S, ?_, ?_⟩
    · intro hcard hw
      have hnot : ¬ ((viable S).card ≤ 1) := by omega
      simp only [win, hnot, decide_false, Bool.false_or, decide_eq_true_eq] at hw
      unfold winningQuestion
      simp only [Bool.false_eq_true, ↓reduceIte]
      set qs := (queries n).filter (fun q =>
        win h (step S q true) = true ∧ win h (step S q false) = true)
      have hne : qs.Nonempty := by
        obtain ⟨q, hq, ht, hf⟩ := hw
        exact ⟨q, Finset.mem_filter.mpr ⟨hq, ht, hf⟩⟩
      rw [dif_pos hne]
      refine ⟨qs.min' hne, rfl, ?_⟩
      have hmem := Finset.mem_filter.mp (Finset.min'_mem qs hne)
      intro b
      cases b
      · exact hmem.2.2
      · exact hmem.2.1
    · intro q hwf
      simp only [win, Bool.or_eq_false_iff, decide_eq_false_iff_not, not_exists, not_and] at hwf
      obtain ⟨q', hq'mem, hq'eq⟩ := OMA.P_mo_339662.exists_equiv_query n q
      have hnotboth : ¬ (win h (step S q true) = true ∧ win h (step S q false) = true) := by
        rintro ⟨ht, hf⟩
        rw [← OMA.P_mo_339662.step_congr S hq'eq true] at ht
        rw [← OMA.P_mo_339662.step_congr S hq'eq false] at hf
        exact hwf.2 q' hq'mem ht hf
      have hchild_false : win h (step S q (respond h S q)) = false := by
        unfold respond
        cases ht : win h (step S q true)
        · simpa using ht
        · cases hf : win h (step S q false)
          · simpa using hf
          · exact absurd ⟨ht, hf⟩ hnotboth
      refine ⟨hchild_false, ?_⟩
      by_contra hle
      have hc : (viable (step S q (respond h S q))).card ≤ 1 := by omega
      have hwt := OMA.P_mo_339662.win_of_card_le_one h _ hc
      rw [hwt] at hchild_false
      cases hchild_false
  · intro n h S
    refine ⟨OMA.P_mo_339662.exactWin_iff_exists_tree n h S, ?_, ?_⟩
    · intro hw
      simp only [exactWin, decide_eq_true_eq] at hw
      unfold winningQuestion
      simp only [↓reduceIte]
      set qs := (queries n).filter (fun q =>
        exactWin h (step S q true) = true ∧ exactWin h (step S q false) = true)
      have hne : qs.Nonempty := by
        obtain ⟨q, hq, ht, hf⟩ := hw
        exact ⟨q, Finset.mem_filter.mpr ⟨hq, ht, hf⟩⟩
      rw [dif_pos hne]
      refine ⟨qs.min' hne, rfl, ?_⟩
      have hmem := Finset.mem_filter.mp (Finset.min'_mem qs hne)
      intro b
      cases b
      · exact hmem.2.2
      · exact hmem.2.1
    · intro q hwf
      simp only [exactWin, decide_eq_false_iff_not, not_exists, not_and] at hwf
      obtain ⟨q', hq'mem, hq'eq⟩ := OMA.P_mo_339662.exists_equiv_query n q
      have hnotboth : ¬ (exactWin h (step S q true) = true ∧ exactWin h (step S q false) = true) := by
        rintro ⟨ht, hf⟩
        rw [← OMA.P_mo_339662.step_congr S hq'eq true] at ht
        rw [← OMA.P_mo_339662.step_congr S hq'eq false] at hf
        exact hwf q' hq'mem ht hf
      have hchild_false : exactWin h (step S q (!(exactWin h (step S q true)))) = false := by
        cases ht : exactWin h (step S q true)
        · simpa using ht
        · cases hf : exactWin h (step S q false)
          · simpa using hf
          · exact absurd ⟨ht, hf⟩ hnotboth
      refine ⟨hchild_false, ?_⟩
      by_contra hle
      have hc : (viable (step S q (!(exactWin h (step S q true))))).card ≤ 1 := by omega
      have hwt := OMA.P_mo_339662.exactWin_of_card_le_one h _ hc
      rw [hwt] at hchild_false
      cases hchild_false
  · intro n
    have hex := OMA.P_mo_339662.exactOptimal_props n
    have hlog : optimal n ≤ 4 * n.log2 + 9 := by
      have h1 : optimal n ≤ 4 * n.log2 + 5 :=
        (OMA.P_mo_339662.optimal_le_iff n (4 * n.log2 + 5)).mpr
          ((OMA.P_mo_339662.win_iff_exists_tree n (4 * n.log2 + 5) (initial n)).mp
            (OMA.P_mo_339662.win_log_initial n))
      omega
    exact ⟨OMA.P_mo_339662.optimal_le_iff n,
      OMA.P_mo_339662.volume_bound_initial n (optimal n) (OMA.P_mo_339662.win_optimal n),
      hlog, hex.1, hex.2.1, hex.2.2.1, hex.2.2.2⟩
