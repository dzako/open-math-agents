import OMAStatements.S_mo_206692
import Mathlib

/-! The semilocalization `R = S⁻¹A`, `S = A \ ⋃ m`, realised inside `F` by
`Localization.subalgebra.ofField`. The ideals `m R` contract to `m` (so they are proper and
distinct). A maximal ideal `M` of `R` contracts to an ideal disjoint from `S`, hence contained
in `⋃ m`, hence (prime avoidance) in one `m`; so `M ≤ m R` and `M = m R`. Conversely `m R` lies
in a maximal ideal, which is some `m' R`, and `m ≤ m'` forces `m = m'`. -/

theorem OMA.solution : type_of% @OMA.S_mo_206692.main := by
  intro A F _ _ _ _ _ s hs hmax
  classical
  obtain ⟨S, hSmem⟩ : ∃ S : Submonoid A, ∀ b, b ∈ S ↔ ∀ m ∈ s, b ∉ m :=
    ⟨{ carrier := {b | ∀ m ∈ s, b ∉ m}
       one_mem' := fun m hm h1 => (hmax m hm).ne_top ((Ideal.eq_top_iff_one _).2 h1)
       mul_mem' := fun {a b} ha hb m hm hab =>
         ((hmax m hm).isPrime.mem_or_mem hab).elim (ha m hm) (hb m hm) },
      fun b => Iff.rfl⟩
  have hS : S ≤ nonZeroDivisors A := by
    intro b hb
    apply mem_nonZeroDivisors_of_ne_zero
    rintro rfl
    obtain ⟨m, hm⟩ := hs
    exact (hSmem 0).1 hb m hm m.zero_mem
  let R := Localization.subalgebra.ofField F S hS
  haveI : IsLocalization S R := Localization.subalgebra.isLocalization_ofField F S hS
  have hdisj : ∀ m ∈ s, Disjoint (S : Set A) (m : Set A) := by
    intro m hm
    rw [Set.disjoint_left]
    intro b hb hbm
    exact (hSmem b).1 hb m hm hbm
  let e : s → Ideal R := fun i => Ideal.map (algebraMap A R) i.val
  have hce : ∀ i : s, Ideal.comap (algebraMap A R) (e i) = i.val := fun i =>
    IsLocalization.under_map_of_isPrime_disjoint S R (hmax _ i.2).isPrime (hdisj _ i.2)
  have hne : ∀ i : s, e i ≠ ⊤ := fun i h =>
    (hmax _ i.2).ne_top (by rw [← hce i, h, Ideal.comap_top])
  have fwd : ∀ M : Ideal R, M.IsMaximal → ∃ i, e i = M := by
    intro M hM
    have hd : Disjoint (S : Set A) (M.comap (algebraMap A R)) :=
      (IsLocalization.disjoint_under_iff S R M).2 hM.ne_top
    have hsub : ((M.comap (algebraMap A R) : Ideal A) : Set A) ⊆
        ⋃ m ∈ (↑s : Set (Ideal A)), ((id m : Ideal A) : Set A) := by
      intro x hx
      have hxS : x ∉ S := fun hxS => Set.disjoint_left.1 hd hxS hx
      rw [hSmem] at hxS
      push Not at hxS
      obtain ⟨m, hm, hxm⟩ := hxS
      exact Set.mem_biUnion (Finset.mem_coe.2 hm) hxm
    obtain ⟨m, hm, hle⟩ := (Ideal.subset_union_prime (f := id) (s := s) ⊥ ⊥
      (fun i hi _ _ => (hmax i hi).isPrime)).1 hsub
    refine ⟨⟨m, hm⟩, ?_⟩
    have hMe : M ≤ e ⟨m, hm⟩ := by
      rw [← IsLocalization.under_le_under_iff S R]
      show Ideal.comap (algebraMap A R) M ≤ Ideal.comap (algebraMap A R) (e ⟨m, hm⟩)
      rw [hce]
      exact hle
    exact (hM.eq_of_le (hne _) hMe).symm
  refine ⟨R, e, ?_, ?_, ?_, hce⟩
  · intro x
    show (∃ (a b : A) (_ : b ∈ S), x = algebraMap A F a * (algebraMap A F b)⁻¹) ↔ _
    simp only [hSmem, div_eq_mul_inv]
    constructor
    · rintro ⟨a, b, hb, rfl⟩; exact ⟨a, b, hb, rfl⟩
    · rintro ⟨a, b, hb, rfl⟩; exact ⟨a, b, hb, rfl⟩
  · intro i j hij
    apply Subtype.ext
    rw [← hce i, ← hce j, hij]
  · intro M
    constructor
    · exact fwd M
    · rintro ⟨i, rfl⟩
      obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal (e i) (hne i)
      obtain ⟨j, rfl⟩ := fwd M hM
      have hij' : i.val ≤ j.val := by
        rw [← hce i, ← hce j]
        exact Ideal.comap_mono hle
      have hij : i = j := Subtype.ext ((hmax _ i.2).eq_of_le (hmax _ j.2).ne_top hij')
      subst hij
      exact hM
