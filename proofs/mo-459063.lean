import OMAStatements.S_mo_459063
import Mathlib

namespace OMA.P_mo_459063

open OMA.S_mo_459063
open scoped Classical

/-- `d` is a power of `b`. -/
def IsPowOf (b d : ℕ) : Prop := ∃ k : ℕ, b ^ k = d

lemma exists_prim : ∀ d : ℕ, 2 ≤ d → ∃ b k, IsPrimitiveBase b ∧ 1 ≤ k ∧ b ^ k = d := by
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
    intro hd
    by_cases hp : IsPrimitiveBase d
    · exact ⟨d, 1, hp, le_rfl, pow_one d⟩
    · have : ∃ a k : ℕ, 2 ≤ a ∧ 2 ≤ k ∧ a ^ k = d := by
        by_contra hcon
        push Not at hcon
        exact hp ⟨hd, fun a k ha hk => hcon a k ha hk⟩
      obtain ⟨a, k, ha, hk, rfl⟩ := this
      have hlt : a < a ^ k := by
        calc a = a ^ 1 := (pow_one a).symm
          _ < a ^ k := Nat.pow_lt_pow_right (by omega) (by omega)
      obtain ⟨b, j, hb, hj, rfl⟩ := ih a hlt ha
      refine ⟨b, j * k, hb, Nat.one_le_iff_ne_zero.mpr (by positivity), ?_⟩
      rw [pow_mul]

lemma prim_unique {b c k l : ℕ} (hb : IsPrimitiveBase b) (hc : IsPrimitiveBase c)
    (hk : 1 ≤ k) (hl : 1 ≤ l) (h : b ^ k = c ^ l) : b = c ∧ k = l := by
  obtain ⟨t, hbt, hct⟩ := Nat.exists_eq_pow_of_pow_eq_pow (Or.inl (by omega)) h
  have hg1 : 0 < Nat.gcd k l := Nat.gcd_pos_of_pos_left _ (by omega)
  have hlg : 1 ≤ l / Nat.gcd k l :=
    (Nat.one_le_div_iff hg1).mpr (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right k l))
  have hkg : 1 ≤ k / Nat.gcd k l :=
    (Nat.one_le_div_iff hg1).mpr (Nat.le_of_dvd (by omega) (Nat.gcd_dvd_left k l))
  have ht2 : 2 ≤ t := by
    by_contra hcon
    push Not at hcon
    interval_cases t
    · rw [zero_pow (by omega)] at hbt; have := hb.1; omega
    · rw [one_pow] at hbt; have := hb.1; omega
  have e1 : l / Nat.gcd k l = 1 := by
    by_contra hne
    exact hb.2 t _ ht2 (by omega) hbt.symm
  have e2 : k / Nat.gcd k l = 1 := by
    by_contra hne
    exact hc.2 t _ ht2 (by omega) hct.symm
  rw [e1, pow_one] at hbt
  rw [e2, pow_one] at hct
  have hbc : b = c := hbt.trans hct.symm
  refine ⟨hbc, ?_⟩
  rw [hbc] at h
  exact Nat.pow_right_injective hc.1 h

lemma pow_ge_two {b k : ℕ} (hb : 2 ≤ b) (hk : 1 ≤ k) : 2 ≤ b ^ k :=
  le_trans hb (Nat.le_self_pow (by omega) b)

lemma powof_exp {b d : ℕ} (hb : IsPrimitiveBase b) (hd : 2 ≤ d) (h : IsPowOf b d) :
    b ^ Nat.log b d = d ∧ 1 ≤ Nat.log b d := by
  obtain ⟨k, rfl⟩ := h
  rw [Nat.log_pow (by have := hb.1; omega)]
  refine ⟨rfl, ?_⟩
  by_contra hk
  push Not at hk
  interval_cases k
  simp at hd

lemma powof_unique {b c d : ℕ} (hb : IsPrimitiveBase b) (hc : IsPrimitiveBase c)
    (hd : 2 ≤ d) (h1 : IsPowOf b d) (h2 : IsPowOf c d) : b = c := by
  obtain ⟨e1, k1⟩ := powof_exp hb hd h1
  obtain ⟨e2, k2⟩ := powof_exp hc hd h2
  exact (prim_unique hb hc k1 k2 (e1.trans e2.symm)).1

lemma exists_unique_base {m d : ℕ} (hd : 2 ≤ d) (hdm : d ≤ m) :
    ∃! c : Base m, IsPowOf c.val.val d := by
  obtain ⟨b, k, hb, hk, rfl⟩ := exists_prim d hd
  have hble : b ≤ m := le_trans (Nat.le_self_pow (by omega) b) hdm
  refine ⟨⟨⟨b, by omega⟩, hb⟩, ⟨k, rfl⟩, fun c hc => ?_⟩
  have := powof_unique c.2 hb hd hc ⟨k, rfl⟩
  apply Subtype.ext; apply Fin.ext; exact this

lemma sum_filter {m : ℕ} (s : Multiset ℕ) (hs : ∀ d ∈ s, ∃! c : Base m, IsPowOf c.val.val d) :
    ∑ c : Base m, s.filter (fun d => IsPowOf c.val.val d) = s := by
  induction s using Multiset.induction_on with
  | empty => simp
  | cons d t ih =>
    have ht : ∀ x ∈ t, ∃! c : Base m, IsPowOf c.val.val x := fun x hx =>
      hs x (Multiset.mem_cons_of_mem hx)
    obtain ⟨c0, hc0, huniq⟩ := hs d (Multiset.mem_cons_self d t)
    have : ∀ c : Base m, (d ::ₘ t).filter (fun x => IsPowOf c.val.val x) =
        (if IsPowOf c.val.val d then {d} else 0) + t.filter (fun x => IsPowOf c.val.val x) := by
      intro c
      rw [Multiset.filter_cons]
    simp_rw [this]
    rw [Finset.sum_add_distrib, ih ht, Finset.sum_eq_single c0]
    · rw [if_pos hc0, Multiset.singleton_add]
    · intro c _ hc
      rw [if_neg]
      intro h
      exact hc (huniq c h)
    · intro h; exact absurd (Finset.mem_univ c0) h

lemma prod_map_pow_eq (b : ℕ) (M : Multiset ℕ) : (M.map fun k => b ^ k).prod = b ^ M.sum := by
  induction M using Multiset.induction_on with
  | empty => simp
  | cons a M ih => simp [ih, pow_add]

lemma filter_map_log {b : ℕ} (hb : IsPrimitiveBase b) (s : Multiset ℕ) (hs : ∀ d ∈ s, 2 ≤ d) :
    ((s.filter (fun d => IsPowOf b d)).map (Nat.log b)).map (fun k => b ^ k) =
      s.filter (fun d => IsPowOf b d) := by
  rw [Multiset.map_map]
  conv_rhs => rw [← Multiset.map_id (s.filter (fun d => IsPowOf b d))]
  apply Multiset.map_congr rfl
  intro d hd
  rw [Multiset.mem_filter] at hd
  exact (powof_exp hb (hs d hd.1) hd.2).1

/-- Exponents at a base. -/
noncomputable def P {m : ℕ} (c : Base m) (s : Multiset ℕ) : Multiset ℕ :=
  (s.filter (fun d => IsPowOf c.val.val d)).map (Nat.log c.val.val)

lemma fact_bounds {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) :
    ∀ d ∈ s.val, 2 ≤ d ∧ d ≤ m := by
  intro d hd
  refine ⟨s.2.1 d hd, ?_⟩
  have : d ∣ s.val.prod := Multiset.dvd_prod hd
  rw [s.2.2] at this
  exact Nat.le_of_dvd hm this

lemma pow_P {m : ℕ} (c : Base m) (s : Multiset ℕ) (hs : ∀ d ∈ s, 2 ≤ d) :
    c.val.val ^ (P c s).sum = (s.filter (fun d => IsPowOf c.val.val d)).prod := by
  rw [P, ← prod_map_pow_eq, filter_map_log c.2 s hs]

lemma P_lt {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) (c : Base m) :
    (P c s.val).sum < m + 1 := by
  have hs : ∀ d ∈ s.val, 2 ≤ d := fun d hd => (fact_bounds hm s d hd).1
  have h1 : c.val.val ^ (P c s.val).sum ∣ m := by
    rw [pow_P c s.val hs]
    have := Multiset.prod_dvd_prod_of_le (Multiset.filter_le (fun d => IsPowOf c.val.val d) s.val)
    rw [s.2.2] at this
    exact this
  have h2 : c.val.val ^ (P c s.val).sum ≤ m := Nat.le_of_dvd hm h1
  have h3 : (P c s.val).sum < 2 ^ (P c s.val).sum := Nat.lt_two_pow_self
  have h4 : 2 ^ (P c s.val).sum ≤ c.val.val ^ (P c s.val).sum :=
    Nat.pow_le_pow_left c.2.1 _
  omega

lemma P_prof {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) :
    ∏ c : Base m, c.val.val ^ (P c s.val).sum = m := by
  have hs : ∀ d ∈ s.val, 2 ≤ d := fun d hd => (fact_bounds hm s d hd).1
  simp_rw [fun c => pow_P c s.val hs]
  rw [← Multiset.prod_sum, sum_filter]
  · exact s.2.2
  · intro d hd
    exact exists_unique_base (fact_bounds hm s d hd).1 (fact_bounds hm s d hd).2

lemma P_pos {m : ℕ} (s : Multiset ℕ) (hs : ∀ d ∈ s, 2 ≤ d) (c : Base m) :
    ∀ {i}, i ∈ P c s → 0 < i := by
  intro i hi
  rw [P, Multiset.mem_map] at hi
  obtain ⟨d, hd, rfl⟩ := hi
  rw [Multiset.mem_filter] at hd
  exact (powof_exp c.2 (hs d hd.1) hd.2).2

abbrev T (m : ℕ) := Σ e : Profiles m, ∀ b : Base m, Nat.Partition (e.val b).val

noncomputable def Phi {m : ℕ} (hm : 1 ≤ m) (s : Factorizations m) : T m :=
  ⟨⟨fun c => ⟨(P c s.val).sum, P_lt hm s c⟩, P_prof hm s⟩,
    fun c => ⟨P c s.val, P_pos s.val (fun d hd => (fact_bounds hm s d hd).1) c, rfl⟩⟩

noncomputable def Q {m : ℕ} (x : T m) : Multiset ℕ :=
  ∑ c : Base m, (x.2 c).parts.map (fun k => c.val.val ^ k)

lemma Q_ge {m : ℕ} (x : T m) : ∀ d ∈ Q x, 2 ≤ d := by
  intro d hd
  rw [Q, Multiset.mem_sum] at hd
  obtain ⟨c, _, hc⟩ := hd
  rw [Multiset.mem_map] at hc
  obtain ⟨k, hk, rfl⟩ := hc
  exact pow_ge_two c.2.1 ((x.2 c).parts_pos hk)

lemma Q_prod {m : ℕ} (x : T m) : (Q x).prod = m := by
  rw [Q, Multiset.prod_sum]
  simp_rw [prod_map_pow_eq, Nat.Partition.parts_sum]
  exact x.1.2

noncomputable def Psi {m : ℕ} (x : T m) : Factorizations m := ⟨Q x, Q_ge x, Q_prod x⟩

lemma filter_fsum {m : ℕ} (f : Base m → Multiset ℕ) (p : ℕ → Prop) :
    (∑ b : Base m, f b).filter p = ∑ b : Base m, (f b).filter p := by
  induction (Finset.univ : Finset (Base m)) using Finset.induction_on with
  | empty => simp
  | insert a S ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Multiset.filter_add, ih]

lemma P_Q {m : ℕ} (x : T m) (c : Base m) : P c (Q x) = (x.2 c).parts := by
  rw [P, Q, filter_fsum, Finset.sum_eq_single c]
  · rw [Multiset.filter_eq_self.mpr, Multiset.map_map]
    · conv_rhs => rw [← Multiset.map_id (x.2 c).parts]
      apply Multiset.map_congr rfl
      intro k _
      exact Nat.log_pow (by have := c.2.1; omega) k
    · intro d hd
      rw [Multiset.mem_map] at hd
      obtain ⟨k, _, rfl⟩ := hd
      exact ⟨k, rfl⟩
  · intro b _ hb
    rw [Multiset.filter_eq_nil]
    intro d hd hpow
    rw [Multiset.mem_map] at hd
    obtain ⟨k, hk, rfl⟩ := hd
    have h2 := pow_ge_two b.2.1 ((x.2 b).parts_pos hk)
    have := powof_unique b.2 c.2 h2 ⟨k, rfl⟩ hpow
    exact hb (Subtype.ext (Fin.ext this))
  · intro h; exact absurd (Finset.mem_univ c) h

lemma part_heq {n n' : ℕ} (p : Nat.Partition n) (q : Nat.Partition n') (h : n = n')
    (hp : p.parts = q.parts) : HEq p q := by
  subst h
  cases p; cases q
  simp only at hp
  subst hp
  rfl

noncomputable def equivT {m : ℕ} (hm : 1 ≤ m) : Factorizations m ≃ T m where
  toFun := Phi hm
  invFun := Psi
  left_inv s := by
    apply Subtype.ext
    show ∑ c : Base m, (P c s.val).map (fun k => c.val.val ^ k) = s.val
    have hs : ∀ d ∈ s.val, 2 ≤ d := fun d hd => (fact_bounds hm s d hd).1
    simp only [P]
    rw [Finset.sum_congr rfl fun c _ => filter_map_log c.2 s.val hs]
    apply sum_filter
    intro d hd
    exact exists_unique_base (fact_bounds hm s d hd).1 (fact_bounds hm s d hd).2
  right_inv x := by
    obtain ⟨⟨e, he⟩, parts⟩ := x
    have key : ∀ c, P c (Q (⟨⟨e, he⟩, parts⟩ : T m)) = (parts c).parts := fun c =>
      P_Q _ c
    have hfst : (Phi hm (Psi (⟨⟨e, he⟩, parts⟩ : T m))).1 = ⟨e, he⟩ := by
      apply Subtype.ext
      funext c
      apply Fin.ext
      show (P c (Q (⟨⟨e, he⟩, parts⟩ : T m))).sum = (e c).val
      rw [key c]
      exact (parts c).parts_sum
    apply Sigma.ext hfst
    apply Function.hfunext rfl
    intro c c' hcc
    have hcc' : c = c' := eq_of_heq hcc
    subst hcc'
    apply part_heq
    · rw [hfst]
    · exact key c

end OMA.P_mo_459063

open OMA.P_mo_459063 in
open scoped Classical in
theorem OMA.solution : type_of% @OMA.S_mo_459063.main := by
  intro m hm
  rw [Nat.card_congr (equivT hm), Nat.card_sigma]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [Nat.card_pi]
  refine Finset.prod_congr rfl fun b _ => ?_
  exact Nat.card_eq_fintype_card
