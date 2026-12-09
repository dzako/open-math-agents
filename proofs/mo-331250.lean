import OMAStatements.S_mo_331250
import Mathlib

-- Proof of mo-331250: stationary game value equals the dyadic threshold table.
-- Soundness by induction on the table recursion; completeness by building a finite
-- partial stationary policy whose stakes avoid every state already used.

namespace OMA.P331250
open OMA.S_mo_331250

lemma winBy_succ (s : ℝ → ℝ) (n : ℕ) (a : ℝ) :
    winBy s (n + 1) a =
      ((if a ≤ s a then 1 else winBy s n (a - s a)) +
        (if 1 ≤ s a then 0 else winBy s n (a / (1 - s a)))) / 2 := rfl

lemma winBy_bounds (s : ℝ → ℝ) : ∀ n a, 0 ≤ winBy s n a ∧ winBy s n a ≤ 1 := by
  intro n
  induction n with
  | zero => intro a; simp [winBy]
  | succ n ih =>
    intro a
    rw [winBy_succ]
    have h1 := ih (a - s a)
    have h2 := ih (a / (1 - s a))
    constructor
    · split_ifs <;> linarith
    · split_ifs <;> linarith

lemma winBy_int (s : ℝ → ℝ) : ∀ n a, ∃ k : ℕ, k ≤ 2 ^ n ∧ (2 : ℝ) ^ n * winBy s n a = k := by
  intro n
  induction n with
  | zero => intro a; exact ⟨0, by simp, by simp [winBy]⟩
  | succ n ih =>
    intro a
    obtain ⟨k1, hk1, e1⟩ := ih (a - s a)
    obtain ⟨k2, hk2, e2⟩ := ih (a / (1 - s a))
    rw [winBy_succ]
    have hp : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
    by_cases ha : a ≤ s a <;> by_cases hb : 1 ≤ s a <;> simp only [ha, hb, if_true, if_false]
    · refine ⟨2 ^ n, by rw [pow_succ]; omega, ?_⟩
      rw [hp]; push_cast; ring
    · refine ⟨2 ^ n + k2, by rw [pow_succ]; omega, ?_⟩
      rw [hp]; push_cast; rw [← e2]; ring
    · refine ⟨k1, by rw [pow_succ]; omega, ?_⟩
      rw [hp]; rw [← e1]; ring
    · refine ⟨k1 + k2, by rw [pow_succ]; omega, ?_⟩
      rw [hp]; push_cast; rw [← e1, ← e2]; ring

lemma below_top (a : ℝ) : below a ⊤ := trivial

lemma below_coe (a : ℝ) (t : ℚ) : below a (t : WithTop ℚ) ↔ a < (t : ℝ) := Iff.rfl

lemma below_mono {a : ℝ} {p q : WithTop ℚ} (hpq : p ≤ q) (hp : below a p) : below a q := by
  induction q using WithTop.recTopCoe with
  | top => trivial
  | coe t =>
    induction p using WithTop.recTopCoe with
    | top => simp at hpq
    | coe r =>
      rw [below_coe] at hp ⊢
      have : r ≤ t := by exact_mod_cast hpq
      have : (r : ℝ) ≤ t := by exact_mod_cast this
      linarith

lemma foldl_max_ge (l : List (WithTop ℚ)) :
    ∀ init, init ≤ l.foldl max init ∧ ∀ e ∈ l, e ≤ l.foldl max init := by
  induction l with
  | nil => intro init; simp
  | cons x l ih =>
    intro init
    obtain ⟨h1, h2⟩ := ih (max init x)
    simp only [List.foldl_cons, List.mem_cons]
    refine ⟨le_trans (le_max_left _ _) h1, ?_⟩
    rintro e (rfl | he)
    · exact le_trans (le_max_right _ _) h1
    · exact h2 e he

lemma below_foldl (a : ℝ) (l : List (WithTop ℚ)) :
    ∀ init, below a (l.foldl max init) → below a init ∨ ∃ e ∈ l, below a e := by
  induction l with
  | nil => intro init h; exact Or.inl h
  | cons x l ih =>
    intro init h
    simp only [List.foldl_cons] at h
    rcases ih _ h with h' | ⟨e, he, h'⟩
    · rcases max_choice init x with hm | hm <;> rw [hm] at h'
      · exact Or.inl h'
      · exact Or.inr ⟨x, by simp, h'⟩
    · exact Or.inr ⟨e, by simp [he], h'⟩

lemma combine_nonneg (p q : WithTop ℚ) (hp : 0 ≤ p) (hq : 0 ≤ q) : 0 ≤ combine p q := by
  induction p using WithTop.recTopCoe with
  | top =>
    induction q using WithTop.recTopCoe with
    | top => exact le_top
    | coe t => exact hq
  | coe h =>
    have h0 : (0 : ℚ) ≤ h := by exact_mod_cast hp
    induction q using WithTop.recTopCoe with
    | top =>
      show (0 : WithTop ℚ) ≤ ((1 + h : ℚ) : WithTop ℚ)
      exact_mod_cast (by linarith)
    | coe t =>
      have t0 : (0 : ℚ) ≤ t := by exact_mod_cast hq
      show (0 : WithTop ℚ) ≤ ((min t (t * (1 + h) / (1 + t)) : ℚ) : WithTop ℚ)
      have : (0 : ℚ) ≤ min t (t * (1 + h) / (1 + t)) := by
        apply le_min t0
        apply div_nonneg <;> nlinarith
      exact_mod_cast this

lemma threshold_nonneg : ∀ n j, 0 ≤ threshold n j := by
  intro n
  induction n with
  | zero => intro j; simp only [threshold]; split_ifs <;> simp
  | succ n ih =>
    intro j
    simp only [threshold]
    split_ifs
    · exact le_top
    · exact le_refl _
    · exact le_trans (combine_nonneg _ _ (ih _) (ih _)) ((foldl_max_ge _ _).1)

lemma threshold_zero (n : ℕ) : threshold n 0 = ⊤ := by
  cases n with
  | zero => simp [threshold]
  | succ n => simp [threshold]

/-- soundness of one round -/
lemma comb_sound (a x : ℝ) (p q : WithTop ℚ) (ha : 0 < a) (hx : 0 < x) (hx1 : x < 1)
    (hp : 0 ≤ p) (H : a ≤ x ∨ below (a - x) p) (T : below (a / (1 - x)) q) :
    below a (combine p q) := by
  have h1x : 0 < 1 - x := by linarith
  induction p using WithTop.recTopCoe with
  | top =>
    induction q using WithTop.recTopCoe with
    | top => trivial
    | coe t =>
      show a < ((t : ℚ) : ℝ)
      rw [below_coe, div_lt_iff₀ h1x] at T
      nlinarith
  | coe h =>
    have h0 : (0 : ℚ) ≤ h := by exact_mod_cast hp
    have h0' : (0 : ℝ) ≤ (h : ℝ) := by exact_mod_cast h0
    induction q using WithTop.recTopCoe with
    | top =>
      show a < (((1 + h : ℚ)) : ℝ)
      push_cast
      rcases H with H | H
      · linarith
      · rw [below_coe] at H; linarith
    | coe t =>
      show a < ((min t (t * (1 + h) / (1 + t)) : ℚ) : ℝ)
      rw [below_coe, div_lt_iff₀ h1x] at T
      have tpos : (0 : ℝ) < t := by nlinarith
      push_cast
      rw [lt_min_iff]
      refine ⟨by nlinarith, ?_⟩
      rw [lt_div_iff₀ (by linarith)]
      rcases H with H | H
      · nlinarith
      · rw [below_coe] at H; nlinarith

/-- soundness -/
theorem sound (s : ℝ → ℝ) (hs : Admissible s) :
    ∀ n a, 0 < a → ∀ j : ℕ, 1 ≤ j → (j : ℝ) ≤ 2 ^ n * winBy s n a → below a (threshold n j) := by
  intro n
  induction n with
  | zero =>
    intro a ha j hj hle
    simp [winBy] at hle
    have : (1 : ℝ) ≤ j := by exact_mod_cast hj
    linarith
  | succ n ih =>
    intro a ha j hj hle
    set x := s a with hxdef
    have hx : 0 < x := hs a ha
    simp only [threshold]
    split_ifs with h1 h2
    · trivial
    · exfalso
      have b := winBy_bounds s (n + 1) a
      have : (2 : ℝ) ^ (n + 1) * winBy s (n + 1) a ≤ 2 ^ (n + 1) := by
        have := b.2; have : (0 : ℝ) < 2 ^ (n + 1) := by positivity
        nlinarith
      have : (j : ℝ) ≤ 2 ^ (n + 1) := by linarith
      have : j ≤ 2 ^ (n + 1) := by exact_mod_cast this
      rw [pow_succ] at this; omega
    · -- main case
      push Not at h1 h2
      rw [winBy_succ, ← hxdef] at hle
      -- heads count
      obtain ⟨hh, hhK, ehh⟩ : ∃ h : ℕ, h ≤ 2 ^ n ∧
          (2 : ℝ) ^ n * (if a ≤ x then 1 else winBy s n (a - x)) = h := by
        split_ifs
        · exact ⟨2 ^ n, le_refl _, by push_cast; ring⟩
        · exact winBy_int s n (a - x)
      obtain ⟨tt, ttK, ett⟩ : ∃ t : ℕ, t ≤ 2 ^ n ∧
          (2 : ℝ) ^ n * (if 1 ≤ x then 0 else winBy s n (a / (1 - x))) = t := by
        split_ifs
        · exact ⟨0, by omega, by simp⟩
        · exact winBy_int s n _
      have hsum : (j : ℝ) ≤ hh + tt := by
        rw [← ehh, ← ett]
        have : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
        rw [this] at hle; linarith
      have hsum' : j ≤ hh + tt := by exact_mod_cast hsum
      obtain ⟨i, hi⟩ : ∃ i, i = j - tt := ⟨_, rfl⟩
      have t1 : 1 ≤ tt := by omega
      have hx1 : x < 1 := by
        by_contra hc
        push Not at hc
        have h0 : (tt : ℝ) = 0 := by rw [← ett]; simp [hc]
        have : tt = 0 := by exact_mod_cast h0
        omega
      have Tb : below (a / (1 - x)) (threshold n tt) := by
        apply ih _ (div_pos ha (by linarith)) tt t1
        rw [← ett]; simp [not_le.mpr hx1]
      have Hb : a ≤ x ∨ below (a - x) (threshold n i) := by
        by_cases hax : a ≤ x
        · exact Or.inl hax
        · right
          push Not at hax
          apply ih _ (by linarith) i (by omega)
          have : (i : ℝ) ≤ hh := by exact_mod_cast (show i ≤ hh by omega)
          rw [← ehh] at this; simpa [not_le.mpr hax] using this
      have hc := comb_sound a x _ _ ha hx hx1 (threshold_nonneg n i) Hb Tb
      apply below_mono _ hc
      have hmem : combine (threshold n i) (threshold n tt) ∈
          (List.range (2 ^ n - (j - 2 ^ n) + 1)).map (fun u =>
            combine (threshold n (j - 2 ^ n + u)) (threshold n (j - (j - 2 ^ n + u)))) := by
        rw [List.mem_map]
        refine ⟨i - (j - 2 ^ n), ?_, ?_⟩
        · rw [List.mem_range]; omega
        · rw [show j - 2 ^ n + (i - (j - 2 ^ n)) = i by omega, show j - i = tt by omega]
      exact (foldl_max_ge _ _).2 _ hmem


lemma comb_choose (a : ℝ) (p q : WithTop ℚ) (ha : 0 < a) (hb : below a (combine p q)) :
    ∃ lo hi : ℝ, 0 ≤ lo ∧ lo < hi ∧ hi ≤ 1 ∧ ∀ x, lo < x → x < hi →
      ((a ≤ x ∨ below (a - x) p) ∧ below (a / (1 - x)) q) := by
  induction p using WithTop.recTopCoe with
  | top =>
    induction q using WithTop.recTopCoe with
    | top => exact ⟨0, 1, le_refl _, one_pos, le_refl _, fun x _ _ => ⟨Or.inr trivial, trivial⟩⟩
    | coe t =>
      have hb' : a < (t : ℝ) := hb
      have tpos : (0 : ℝ) < t := by linarith
      refine ⟨0, 1 - a / t, le_refl _, ?_, ?_, ?_⟩
      · have : a / t < 1 := (div_lt_one tpos).2 hb'
        linarith
      · have : 0 < a / t := div_pos ha tpos
        linarith
      · intro x hx0 hx1
        refine ⟨Or.inr trivial, ?_⟩
        rw [below_coe]
        have h1 : a / t < 1 - x := by linarith
        have h1x : 0 < 1 - x := by have : 0 < a / t := div_pos ha tpos; linarith
        rw [div_lt_iff₀ tpos] at h1
        rw [div_lt_iff₀ h1x]; linarith
  | coe h =>
    induction q using WithTop.recTopCoe with
    | top =>
      have hb' : a < (((1 + h : ℚ)) : ℝ) := hb
      push_cast at hb'
      refine ⟨max 0 (a - h), 1, le_max_left _ _, ?_, le_refl _, ?_⟩
      · rw [max_lt_iff]; constructor <;> linarith
      · intro x hx0 _
        refine ⟨Or.inr ?_, trivial⟩
        rw [below_coe]
        have := lt_of_le_of_lt (le_max_right _ _) hx0
        linarith
    | coe t =>
      have hb' : a < ((min t (t * (1 + h) / (1 + t)) : ℚ) : ℝ) := hb
      push_cast at hb'
      rw [lt_min_iff] at hb'
      obtain ⟨hat, hb2⟩ := hb'
      have tpos : (0 : ℝ) < t := by linarith
      rw [lt_div_iff₀ (by linarith)] at hb2
      have hat' : a / t < 1 := (div_lt_one tpos).2 hat
      have hdiv : a / t * t = a := div_mul_cancel₀ a (ne_of_gt tpos)
      refine ⟨max 0 (a - h), 1 - a / t, le_max_left _ _, ?_, ?_, ?_⟩
      · rw [max_lt_iff]; constructor
        · linarith
        · -- a - h < 1 - a/t  <=>  a + a/t < 1 + h
          by_contra hc
          push Not at hc
          have : (1 + h) * t ≤ (a + a / t) * t := by nlinarith
          nlinarith
      · have : 0 < a / t := div_pos ha tpos
        linarith
      · intro x hx0 hx1
        have h1x : 0 < 1 - x := by have : 0 < a / t := div_pos ha tpos; linarith
        refine ⟨Or.inr ?_, ?_⟩
        · rw [below_coe]
          have := lt_of_le_of_lt (le_max_right _ _) hx0
          linarith
        · rw [below_coe, div_lt_iff₀ h1x]
          have h1 : a / t < 1 - x := by linarith
          rw [div_lt_iff₀ tpos] at h1
          linarith

/-- completeness: a finite partial stationary policy realizes the table value. -/
theorem complete : ∀ n a, 0 < a → ∀ j : ℕ, below a (threshold n j) → ∀ F : Finset ℝ, a ∉ F →
    ∃ S : Finset ℝ, ∃ p : ℝ → ℝ, Disjoint S F ∧ (∀ y ∈ S, 0 < p y) ∧
      ∀ s : ℝ → ℝ, (∀ y ∈ S, s y = p y) → (j : ℝ) ≤ 2 ^ n * winBy s n a := by
  intro n
  induction n with
  | zero =>
    intro a ha j hb F _
    refine ⟨∅, fun _ => 1, by simp, by simp, fun s _ => ?_⟩
    cases j with
    | zero => simp [winBy]
    | succ j =>
      exfalso
      have hb' : below a (threshold 0 (j + 1)) := hb
      simp only [threshold, Nat.add_one_ne_zero, if_false] at hb'
      have : a < ((0 : ℚ) : ℝ) := hb'
      simp at this; linarith
  | succ n ih =>
    intro a ha j hb F haF
    simp only [threshold] at hb
    split_ifs at hb with h1 h2
    · refine ⟨{a}, fun _ => a, by simpa using haF, by simp [ha], fun s hs => ?_⟩
      have hsa : s a = a := hs a (by simp)
      rw [winBy_succ, hsa]
      simp only [le_refl, if_true]
      have hT : 0 ≤ (if 1 ≤ a then (0 : ℝ) else winBy s n (a / (1 - a))) := by
        split_ifs
        · exact le_refl _
        · exact (winBy_bounds s n _).1
      have : (j : ℝ) ≤ 2 ^ n := by exact_mod_cast h1
      have : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
      rw [this]; nlinarith
    · exfalso
      have : a < ((0 : ℚ) : ℝ) := hb
      simp at this; linarith
    · push Not at h1 h2
      -- extract the index i
      obtain ⟨i, hi1, hi2, hbi⟩ : ∃ i, j - 2 ^ n ≤ i ∧ i ≤ 2 ^ n ∧
          below a (combine (threshold n i) (threshold n (j - i))) := by
        rcases below_foldl a _ _ hb with h | ⟨e, he, h⟩
        · refine ⟨j - 2 ^ n, le_refl _, by omega, ?_⟩
          rw [show j - (j - 2 ^ n) = 2 ^ n by omega]; exact h
        · rw [List.mem_map] at he
          obtain ⟨u, hu, rfl⟩ := he
          rw [List.mem_range] at hu
          exact ⟨j - 2 ^ n + u, by omega, by omega, h⟩
      obtain ⟨lo, hi, hlo, hlohi, hhi, hx⟩ := comb_choose a _ _ ha hbi
      obtain ⟨x, hxI, hxB⟩ := (Set.Ioo_infinite hlohi).exists_notMem_finset
        (F.image (fun f => a - f) ∪ F.image (fun f => 1 - a / f))
      obtain ⟨hx0, hx1⟩ := hxI
      have xpos : 0 < x := by linarith
      have x1 : x < 1 := by linarith
      have h1x : 0 < 1 - x := by linarith
      obtain ⟨HH, TT⟩ := hx x hx0 hx1
      set c := a / (1 - x) with hc
      have cpos : 0 < c := div_pos ha h1x
      have hac : a < c := by
        rw [hc, lt_div_iff₀ h1x]; nlinarith
      have cF : c ∉ F := by
        intro hcF
        apply hxB
        rw [Finset.mem_union]; right
        rw [Finset.mem_image]
        refine ⟨c, hcF, ?_⟩
        rw [hc]; field_simp; ring
      -- heads subtree
      obtain ⟨Sh, ph, hSh, hph, hHead⟩ : ∃ Sh : Finset ℝ, ∃ ph : ℝ → ℝ,
          Disjoint Sh (insert a (insert c F)) ∧ (∀ y ∈ Sh, 0 < ph y) ∧
          ∀ s : ℝ → ℝ, (∀ y ∈ Sh, s y = ph y) →
            (i : ℝ) ≤ 2 ^ n * (if a ≤ x then 1 else winBy s n (a - x)) := by
        by_cases hax : a ≤ x
        · refine ⟨∅, fun _ => 1, by simp, by simp, fun s _ => ?_⟩
          simp only [hax, if_true, mul_one]
          exact_mod_cast hi2
        · have Hb : below (a - x) (threshold n i) := HH.resolve_left hax
          push Not at hax
          have bpos : 0 < a - x := by linarith
          have bF : a - x ∉ insert a (insert c F) := by
            simp only [Finset.mem_insert, not_or]
            refine ⟨by linarith, by linarith, ?_⟩
            intro hbF
            apply hxB
            rw [Finset.mem_union]; left
            rw [Finset.mem_image]
            exact ⟨a - x, hbF, by ring⟩
          obtain ⟨Sh, ph, d, pp, hh⟩ := ih (a - x) bpos i Hb _ bF
          refine ⟨Sh, ph, d, pp, fun s hs => ?_⟩
          simp only [not_le.mpr hax, if_false]
          exact hh s hs
      -- tails subtree
      have cFt : c ∉ insert a (F ∪ Sh) := by
        simp only [Finset.mem_insert, Finset.mem_union, not_or]
        refine ⟨by linarith, cF, ?_⟩
        intro hcS
        exact Finset.disjoint_left.mp hSh hcS (by simp)
      obtain ⟨St, pt, hSt, hpt, hTail⟩ := ih c cpos (j - i) TT _ cFt
      classical
      refine ⟨insert a (Sh ∪ St), fun y => if y = a then x else if y ∈ Sh then ph y else pt y,
        ?_, ?_, ?_⟩
      · rw [Finset.disjoint_insert_left]
        refine ⟨haF, Finset.disjoint_union_left.mpr ⟨?_, ?_⟩⟩
        · exact Finset.disjoint_of_subset_right
            (fun z hz => Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz)) hSh
        · exact Finset.disjoint_of_subset_right
            (fun z hz => Finset.mem_insert_of_mem (Finset.mem_union_left _ hz)) hSt
      · intro y hy
        by_cases hya : y = a
        · simp [hya, xpos]
        · simp only [hya, if_false]
          split_ifs with hyS
          · exact hph y hyS
          · rw [Finset.mem_insert, Finset.mem_union] at hy
            rcases hy with h | h | h
            · exact absurd h hya
            · exact absurd h hyS
            · exact hpt y h
      · intro s hs
        have hsa : s a = x := by simpa using hs a (by simp)
        have hsh : ∀ y ∈ Sh, s y = ph y := by
          intro y hy
          have hya : y ≠ a := by
            intro e; subst e
            exact Finset.disjoint_left.mp hSh hy (by simp)
          have := hs y (by simp [hy])
          simpa [hya, hy] using this
        have hst : ∀ y ∈ St, s y = pt y := by
          intro y hy
          have hya : y ≠ a := by
            intro e; subst e
            exact Finset.disjoint_left.mp hSt hy (by simp)
          have hyS : y ∉ Sh := by
            intro hyS
            exact Finset.disjoint_left.mp hSt hy (by simp [hyS])
          have := hs y (by simp [hy])
          simpa [hya, hyS] using this
        have e1 := hHead s hsh
        have e2 := hTail s hst
        rw [winBy_succ, hsa]
        simp only [not_le.mpr x1, if_false]
        have hji : (j : ℝ) = (i : ℝ) + ((j - i : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]; ring
        have : (2 : ℝ) ^ (n + 1) = 2 * 2 ^ n := by ring
        rw [this, hji]
        rw [← hc]
        nlinarith

lemma policy_le_one (s : ℝ → ℝ) (a : ℝ) : policyValue s a ≤ 1 := by
  unfold policyValue
  exact csSup_le (Set.range_nonempty _) (by rintro _ ⟨n, rfl⟩; exact (winBy_bounds s n a).2)

lemma winBy_le_policy (s : ℝ → ℝ) (n : ℕ) (a : ℝ) : winBy s n a ≤ policyValue s a := by
  unfold policyValue
  exact le_csSup ⟨1, by rintro _ ⟨m, rfl⟩; exact (winBy_bounds s m a).2⟩ ⟨n, rfl⟩

lemma game_bdd (a : ℝ) : BddAbove {p | ∃ s, Admissible s ∧ p = policyValue s a} :=
  ⟨1, by rintro _ ⟨s, _, rfl⟩; exact policy_le_one s a⟩

lemma policy_le_game (s : ℝ → ℝ) (hs : Admissible s) (a : ℝ) :
    policyValue s a ≤ gameValue a :=
  le_csSup (game_bdd a) ⟨s, hs, rfl⟩

lemma table_le_one (n : ℕ) (a : ℝ) : tableValue n a ≤ 1 := by
  classical
  unfold tableValue
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [div_le_one hp]
  have : ((Finset.range (2 ^ n)).filter (fun i => below a (threshold n (i + 1)))).card ≤ 2 ^ n := by
    calc _ ≤ (Finset.range (2 ^ n)).card := Finset.card_filter_le _ _
      _ = 2 ^ n := Finset.card_range _
  exact_mod_cast this

lemma table_bdd (a : ℝ) : BddAbove (Set.range fun n => tableValue n a) :=
  ⟨1, by rintro _ ⟨n, rfl⟩; exact table_le_one n a⟩

lemma winBy_le_table (s : ℝ → ℝ) (hs : Admissible s) (n : ℕ) (a : ℝ) (ha : 0 < a) :
    winBy s n a ≤ tableValue n a := by
  classical
  obtain ⟨k, hk, ek⟩ := winBy_int s n a
  unfold tableValue
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  rw [le_div_iff₀ hp]
  have hsub : Finset.range k ⊆ (Finset.range (2 ^ n)).filter (fun i => below a (threshold n (i + 1))) := by
    intro i hi
    rw [Finset.mem_range] at hi
    rw [Finset.mem_filter, Finset.mem_range]
    refine ⟨by omega, ?_⟩
    apply sound s hs n a ha (i + 1) (by omega)
    rw [ek]; exact_mod_cast hi
  have h3 := Finset.card_le_card hsub
  rw [Finset.card_range] at h3
  have h4 : (k : ℝ) ≤ (((Finset.range (2 ^ n)).filter
      (fun i => below a (threshold n (i + 1)))).card : ℝ) := by exact_mod_cast h3
  linarith [ek]

lemma realize (n : ℕ) (a : ℝ) (ha : 0 < a) (j : ℕ) (hb : below a (threshold n j)) :
    ∃ s : ℝ → ℝ, Admissible s ∧ (j : ℝ) ≤ 2 ^ n * winBy s n a := by
  classical
  obtain ⟨S, p, _, hp, hS⟩ := complete n a ha j hb ∅ (by simp)
  refine ⟨fun y => if y ∈ S then p y else 1, fun y _ => ?_, hS _ (fun y hy => by simp [hy])⟩
  dsimp only
  split_ifs with h
  · exact hp y h
  · exact one_pos

lemma antitone_below (n : ℕ) (a : ℝ) (ha : 0 < a) (j j' : ℕ) (hb : below a (threshold n j))
    (h1 : 1 ≤ j') (h2 : j' ≤ j) : below a (threshold n j') := by
  obtain ⟨s, hs, hle⟩ := realize n a ha j hb
  apply sound s hs n a ha j' h1
  have : (j' : ℝ) ≤ j := by exact_mod_cast h2
  linarith

lemma table_le_game (n : ℕ) (a : ℝ) (ha : 0 < a) : tableValue n a ≤ gameValue a := by
  classical
  set c := ((Finset.range (2 ^ n)).filter (fun i => below a (threshold n (i + 1)))).card with hc
  have hbc : below a (threshold n c) := by
    by_cases c0 : c = 0
    · rw [c0, threshold_zero]; trivial
    · by_contra hn
      have hsub : (Finset.range (2 ^ n)).filter (fun i => below a (threshold n (i + 1))) ⊆
          Finset.range (c - 1) := by
        intro i hi
        rw [Finset.mem_filter] at hi
        rw [Finset.mem_range]
        by_contra hci
        exact hn (antitone_below n a ha (i + 1) c hi.2 (by omega) (by omega))
      have := Finset.card_le_card hsub
      rw [Finset.card_range, ← hc] at this
      omega
  obtain ⟨s, hs, hle⟩ := realize n a ha c hbc
  have hp : (0 : ℝ) < 2 ^ n := by positivity
  have : tableValue n a ≤ winBy s n a := by
    unfold tableValue
    rw [← hc, div_le_iff₀ hp]; linarith
  exact le_trans this (le_trans (winBy_le_policy s n a) (policy_le_game s hs a))

theorem main' : ∀ a : ℝ, 0 < a →
    gameValue a = sSup (Set.range fun n => tableValue n a) := by
  intro a ha
  apply le_antisymm
  · unfold gameValue
    apply csSup_le
    · exact ⟨_, fun _ => 1, fun y _ => one_pos, rfl⟩
    · rintro _ ⟨s, hs, rfl⟩
      unfold policyValue
      apply csSup_le (Set.range_nonempty _)
      rintro _ ⟨n, rfl⟩
      exact le_trans (winBy_le_table s hs n a ha) (le_csSup (table_bdd a) ⟨n, rfl⟩)
  · apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨n, rfl⟩
    exact table_le_game n a ha

end OMA.P331250

theorem OMA.solution : type_of% @OMA.S_mo_331250.main := OMA.P331250.main'
