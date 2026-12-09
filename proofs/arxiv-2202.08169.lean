import OMAStatements.S_arxiv_2202_08169
import Mathlib

open OMA.S_arxiv_2202_08169 in
lemma pw_hom {G Q : Type} [Group G] [Group Q] (φ : G →* Q) (e : ℕ) (he : ∀ x : Q, x ^ e = 1)
    (g : List G) (n j : ℤ) : φ (powerWord g (n + e * j)) = φ (powerWord g n) := by
  unfold powerWord
  rw [map_list_prod, map_list_prod, List.map_map, List.map_map]
  congr 1
  apply List.map_congr_left
  intro x _
  simp only [Function.comp_apply]
  rw [map_zpow, map_zpow, zpow_add, zpow_mul, zpow_natCast, he, one_zpow, mul_one]

open OMA.S_arxiv_2202_08169 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2202_08169.main := by
  intro G _ g
  constructor
  · intro hfin
    refine ⟨Monoid.exponent G, by exact_mod_cast Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite,
      fun n => ?_⟩
    have := pw_hom (MonoidHom.id G) (Monoid.exponent G) Monoid.pow_exponent_eq_one g n 1
    simp only [MonoidHom.id_apply, mul_one] at this
    rw [this]
  · intro hrf n hne
    obtain ⟨H, hH⟩ := Group.exists_finiteIndexNormalSubgroup_notMem _ hne
    let φ := QuotientGroup.mk' H.toSubgroup
    have hφ : φ (powerWord g n) ≠ 1 := by
      intro h
      apply hH
      exact (QuotientGroup.eq_one_iff _).mp h
    refine ⟨Monoid.exponent (G ⧸ H.toSubgroup),
      by exact_mod_cast Nat.pos_of_ne_zero Monoid.exponent_ne_zero_of_finite, fun j hj => hφ ?_⟩
    rw [← pw_hom φ _ Monoid.pow_exponent_eq_one g n j, hj, map_one]
