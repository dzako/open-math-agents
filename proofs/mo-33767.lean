import OMAStatements.S_mo_33767
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_33767.main := by
  have d3 : ∀ c : Equiv.Perm (Fin 4), c ≠ 1 →
      4 ≤ ((Finset.univ.image fun g : Equiv.Perm (Fin 4) => g * c * g⁻¹) ∪ {1}).card := by
    decide +kernel
  have d8 : 9 ≤ (Finset.univ.image fun g : Equiv.Perm (Fin 4) => g ^ 3).card := by
    decide +kernel
  have hG : Nat.card (Equiv.Perm (Fin 4)) = 24 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_perm, Fintype.card_fin]
    rfl
  refine ⟨fun G _ _ k hcard => ?_, ?_⟩
  · have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    obtain ⟨P⟩ : Nonempty (Sylow 3 G) := inferInstance
    have hP : Nat.card P = 3 ^ k := by
      rw [Sylow.card_eq_multiplicity, hcard, Nat.factorization_mul (by positivity) (by norm_num),
        Nat.factorization_pow, Nat.prime_three.factorization, Nat.prime_two.factorization]
      simp
    have hidx : (P : Subgroup G).index = 2 := by
      have h := (P : Subgroup G).card_mul_index
      rw [hP, hcard] at h
      have h3 : 0 < 3 ^ k := by positivity
      exact Nat.eq_of_mul_eq_mul_left h3 h
    exact ⟨P, Subgroup.normal_of_index_eq_two hidx, hP⟩
  · rintro ⟨N, hN, h8 | h3⟩
    · have hidx : N.index = 3 := by
        have h := N.card_mul_index
        rw [h8, hG] at h
        omega
      have hsub : ((Finset.univ.image fun g : Equiv.Perm (Fin 4) => g ^ 3 :
          Finset (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) ⊆ N := by
        intro x hx
        simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range] at hx
        obtain ⟨g, rfl⟩ := hx
        have hq : ((g : Equiv.Perm (Fin 4) ⧸ N)) ^ 3 = 1 := by
          have := pow_card_eq_one' (G := Equiv.Perm (Fin 4) ⧸ N) (x := (g : Equiv.Perm (Fin 4) ⧸ N))
          rwa [← Subgroup.index, hidx] at this
        rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff] at hq
        exact hq
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, h8] at hle
      omega
    · rcases N.bot_or_exists_ne_one with hbot | ⟨c, hc, hc1⟩
      · rw [hbot, Subgroup.card_bot] at h3
        omega
      have hsub : (((Finset.univ.image fun g : Equiv.Perm (Fin 4) => g * c * g⁻¹) ∪ {1} :
          Finset (Equiv.Perm (Fin 4))) : Set (Equiv.Perm (Fin 4))) ⊆ N := by
        intro x hx
        simp only [Finset.coe_union, Finset.coe_image, Finset.coe_univ, Set.image_univ,
          Finset.coe_singleton, Set.mem_union, Set.mem_range, Set.mem_singleton_iff] at hx
        rcases hx with ⟨g, rfl⟩ | rfl
        · exact hN.conj_mem c hc g
        · exact N.one_mem
      have hle := Set.ncard_le_ncard hsub (Set.toFinite _)
      rw [Set.ncard_coe_finset, ← Nat.card_coe_set_eq, SetLike.coe_sort_coe, h3] at hle
      have := d3 c hc1
      omega
