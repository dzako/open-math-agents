import OMAStatements.S_arxiv_2403_19804
import Mathlib

namespace OMA.P_arxiv_2403_19804

open OMA.S_arxiv_2403_19804

def ok (ν : ℕ) : ℕ → ℕ → List ℕ → Prop
  | _, _, [] => True
  | η, a, b :: l => ν ≤ b ∧ (if Even η then b < a else b ≤ a) ∧ ok ν (η + 1) b l

def T (ν η a : ℕ) : Set (List ℕ) := {t | ok ν η a t}

lemma ok_le (ν : ℕ) : ∀ (t : List ℕ) (η a : ℕ), ok ν η a t → ∀ m ∈ t, ν ≤ m ∧ m ≤ a
  | [], _, _, _ => by simp
  | b :: l, η, a, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have hb : b ≤ a := by split_ifs at h2 <;> omega
    have ih := ok_le ν l (η + 1) b h3
    intro m hm
    simp only [List.mem_cons] at hm
    rcases hm with rfl | hm
    · exact ⟨h1, hb⟩
    · have := ih m hm; omega

lemma ok_length (ν : ℕ) : ∀ (t : List ℕ) (η a : ℕ), ν ≤ a → ok ν η a t →
    t.length + (if Even η then 1 else 0) ≤ 2 * (a - ν) + 1
  | [], η, a, _, _ => by split_ifs <;> simp
  | b :: l, η, a, _, h => by
    obtain ⟨h1, h2, h3⟩ := h
    have ih := ok_length ν l (η + 1) b h1 h3
    simp only [List.length_cons]
    by_cases he : Even η
    · have he' : ¬ Even (η + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      rw [if_pos he] at h2 ⊢; rw [if_neg he'] at ih; omega
    · have he' : Even (η + 1) := by rw [Nat.even_add_one]; exact he
      rw [if_neg he] at h2 ⊢; rw [if_pos he'] at ih; omega

lemma chain_iff (ν : ℕ) : ∀ (t : List ℕ) (η a : ℕ),
    ((∀ m ∈ t, ν ≤ m) ∧ ∀ i (h : i + 1 < (a :: t).length),
      if Even (i + η) then (a :: t)[i + 1] < (a :: t)[i] else (a :: t)[i + 1] ≤ (a :: t)[i])
      ↔ ok ν η a t
  | [], η, a => by simp [ok]
  | b :: l, η, a => by
    have ih := chain_iff ν l (η + 1) b
    simp only [ok]
    rw [← ih]
    constructor
    · rintro ⟨hm, hi⟩
      refine ⟨hm b (by simp), ?_, fun m hm' => hm m (by simp [hm']), ?_⟩
      · have := hi 0 (by simp)
        simpa using this
      · intro i hi'
        have := hi (i + 1) (by simp at hi' ⊢; omega)
        have e : i + 1 + η = i + (η + 1) := by ring
        rw [e] at this
        simpa using this
    · rintro ⟨hb, h0, hm, hi⟩
      refine ⟨?_, ?_⟩
      · intro m hm'
        simp only [List.mem_cons] at hm'
        rcases hm' with rfl | hm'
        · exact hb
        · exact hm m hm'
      · intro i hi'
        cases i with
        | zero => simpa using h0
        | succ i =>
          have := hi i (by simp at hi' ⊢; omega)
          have e : i + 1 + η = i + (η + 1) := by ring
          rw [e]
          simpa using this

lemma F_eq (n ν μ η : ℕ) (hν : 1 ≤ ν) (hνμ : ν ≤ μ) (hμ : μ ≤ n) :
    F n ν μ η = List.cons μ '' T ν η μ := by
  ext l
  constructor
  · rintro ⟨h1, h2, h3, h4, h5⟩
    cases l with
    | nil => simp at h1
    | cons a t =>
      simp only [List.head?_cons, Option.some.injEq] at h3
      subst h3
      refine ⟨t, ?_, rfl⟩
      exact (chain_iff ν t η a).1 ⟨fun m hm => (h4 m (by simp [hm])).1, h5⟩
  · rintro ⟨t, ht, rfl⟩
    have ht' : ok ν η μ t := ht
    have hok := (chain_iff ν t η μ).2 ht'
    have hle := ok_le ν t η μ ht'
    have hlen := ok_length ν t η μ hνμ ht'
    refine ⟨by simp, ?_, by simp, ?_, hok.2⟩
    · simp only [List.length_cons]
      split_ifs at hlen <;> omega
    · intro m hm
      simp only [List.mem_cons] at hm
      rcases hm with rfl | hm
      · exact ⟨hνμ, le_rfl⟩
      · exact hle m hm

lemma T_base_even (ν η : ℕ) (he : Even η) : T ν η ν = {[]} := by
  ext t
  cases t with
  | nil => simp [T, ok]
  | cons b l =>
    simp only [T, Set.mem_ofPred_eq, ok, if_pos he, Set.mem_singleton_iff, List.cons_ne_nil,
      iff_false]
    rintro ⟨h1, h2, _⟩
    omega

lemma T_base_odd (ν η : ℕ) (he : ¬ Even η) : T ν η ν = {[], [ν]} := by
  have he' : Even (η + 1) := by rw [Nat.even_add_one]; exact he
  ext t
  cases t with
  | nil => simp [T, ok]
  | cons b l =>
    simp only [T, Set.mem_ofPred_eq, ok, if_neg he, Set.mem_insert_iff, Set.mem_singleton_iff,
      List.cons_ne_nil, false_or, List.cons.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      refine ⟨by omega, ?_⟩
      cases l with
      | nil => rfl
      | cons c l' =>
        simp only [ok, if_pos he'] at h3
        omega
    · rintro ⟨rfl, rfl⟩
      simp [ok]

lemma T_step_even (ν η a : ℕ) (he : Even η) (ha : ν ≤ a) :
    T ν η (a + 1) = T ν η a ∪ List.cons a '' T ν (η + 1) a := by
  ext t
  cases t with
  | nil => simp [T, ok]
  | cons b l =>
    simp only [T, Set.mem_union, Set.mem_ofPred_eq, ok, if_pos he, Set.mem_image,
      List.cons.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hb : b < a
      · exact Or.inl ⟨h1, hb, h3⟩
      · have : b = a := by omega
        subst this
        exact Or.inr ⟨l, h3, rfl, rfl⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨x, hx, rfl, rfl⟩)
      · exact ⟨h1, by omega, h3⟩
      · exact ⟨ha, by omega, hx⟩

lemma T_step_odd (ν η a : ℕ) (he : ¬ Even η) (ha : ν ≤ a) :
    T ν η (a + 1) = T ν η a ∪ List.cons (a + 1) '' T ν (η + 1) (a + 1) := by
  ext t
  cases t with
  | nil => simp [T, ok]
  | cons b l =>
    simp only [T, Set.mem_union, Set.mem_ofPred_eq, ok, if_neg he, Set.mem_image,
      List.cons.injEq]
    constructor
    · rintro ⟨h1, h2, h3⟩
      by_cases hb : b ≤ a
      · exact Or.inl ⟨h1, hb, h3⟩
      · have : b = a + 1 := by omega
        subst this
        exact Or.inr ⟨l, h3, rfl, rfl⟩
    · rintro (⟨h1, h2, h3⟩ | ⟨x, hx, rfl, rfl⟩)
      · exact ⟨h1, by omega, h3⟩
      · exact ⟨by omega, le_rfl, hx⟩

lemma disj_even (ν η a : ℕ) (he : Even η) :
    Disjoint (T ν η a) (List.cons a '' T ν (η + 1) a) := by
  rw [Set.disjoint_left]
  rintro t ht ⟨x, _, rfl⟩
  have h : ok ν η a (a :: x) := ht
  simp only [ok, if_pos he] at h
  omega

lemma disj_odd (ν η a : ℕ) (he : ¬ Even η) :
    Disjoint (T ν η a) (List.cons (a + 1) '' T ν (η + 1) (a + 1)) := by
  rw [Set.disjoint_left]
  rintro t ht ⟨x, _, rfl⟩
  have h : ok ν η a ((a + 1) :: x) := ht
  simp only [ok, if_neg he] at h
  omega

lemma fin_of (s : Set (List ℕ)) (k : ℕ) (h : s.ncard = Nat.fib (k + 1)) : s.Finite :=
  Set.finite_of_ncard_ne_zero (by rw [h]; exact (Nat.fib_pos.mpr (by omega)).ne')

lemma count (ν : ℕ) : ∀ k : ℕ,
    (∀ η, Even η → (T ν η (ν + k)).ncard = Nat.fib (2 * k + 2)) ∧
    (∀ η, ¬ Even η → (T ν η (ν + k)).ncard = Nat.fib (2 * k + 3))
  | 0 => by
    refine ⟨fun η he => ?_, fun η he => ?_⟩
    · rw [Nat.add_zero, T_base_even ν η he]
      simp
    · rw [Nat.add_zero, T_base_odd ν η he]
      rw [Set.ncard_pair (by simp)]
      rfl
  | k + 1 => by
    obtain ⟨ihe, iho⟩ := count ν k
    have hev : ∀ η, Even η → (T ν η (ν + (k + 1))).ncard = Nat.fib (2 * (k + 1) + 2) := by
      intro η he
      have ho : ¬ Even (η + 1) := by rw [Nat.even_add_one]; exact not_not.mpr he
      have h1 := ihe η he
      have h2 := iho (η + 1) ho
      rw [show ν + (k + 1) = ν + k + 1 by ring, T_step_even ν η (ν + k) he (by omega),
        Set.ncard_union_eq (disj_even ν η (ν + k) he) (fin_of _ (2 * k + 1) h1)
          ((fin_of _ (2 * k + 2) h2).image _),
        Set.ncard_image_of_injective _ List.cons_injective, h1, h2,
        show 2 * (k + 1) + 2 = (2 * k + 2) + 2 by ring, Nat.fib_add_two (n := 2 * k + 2)]
    refine ⟨hev, fun η he => ?_⟩
    have hE : Even (η + 1) := by rw [Nat.even_add_one]; exact he
    have h1 := iho η he
    have h2 := hev (η + 1) hE
    have h2' : (T ν (η + 1) (ν + k + 1)).ncard = Nat.fib (2 * (k + 1) + 2) := by
      rw [← h2]
      rfl
    rw [show ν + (k + 1) = ν + k + 1 by ring, T_step_odd ν η (ν + k) he (by omega),
      Set.ncard_union_eq (disj_odd ν η (ν + k) he) (fin_of _ (2 * k + 2) h1)
        ((fin_of _ (2 * k + 3) h2').image _),
      Set.ncard_image_of_injective _ List.cons_injective, h1, h2',
      show 2 * (k + 1) + 3 = (2 * k + 3) + 2 by ring, Nat.fib_add_two (n := 2 * k + 3),
      show 2 * (k + 1) + 2 = 2 * k + 3 + 1 by ring]

theorem solution_main : type_of% @OMA.S_arxiv_2403_19804.main := by
  intro n ν μ h1 h2 h3
  obtain ⟨k, rfl⟩ : ∃ k, μ = ν + k := ⟨μ - ν, by omega⟩
  have hk : ν + k - ν = k := by omega
  rw [F_eq n ν (ν + k) 1 h1 h2 h3, F_eq n ν (ν + k) 2 h1 h2 h3,
    Set.ncard_image_of_injective _ List.cons_injective,
    Set.ncard_image_of_injective _ List.cons_injective, hk]
  exact ⟨(count ν k).2 1 (by decide), (count ν k).1 2 (by decide)⟩

end OMA.P_arxiv_2403_19804

theorem OMA.solution : type_of% @OMA.S_arxiv_2403_19804.main :=
  OMA.P_arxiv_2403_19804.solution_main
