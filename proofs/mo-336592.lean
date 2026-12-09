import OMAStatements.S_mo_336592

namespace OMA_mo_336592

open Subgroup

private lemma not_simple_of_card_mul_prime {G : Type} [Group G] [Finite G]
    {p q : ℕ} (hp : p.Prime) (hq : q.Prime) (hcard : Nat.card G = p * q) :
    ¬ IsSimpleGroup G := by
  intro hsimp
  have : Fintype G := Fintype.ofFinite G
  have hcard' : Fintype.card G = p * q := by simpa [Nat.card_eq_fintype_card] using hcard
  rcases lt_trichotomy p q with hpq | rfl | hqp
  · have : Fact q.Prime := ⟨hq⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow q G))
    have hP_card : Nat.card P = q := by
      have h1 := P.card_eq_multiplicity
      rw [hcard] at h1
      have hndvd : ¬ q ∣ p := by
        intro hd
        have hle := Nat.le_of_dvd hp.pos hd
        omega
      have hfac : (p * q).factorization q = 1 := by
        rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
          hq.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd, zero_add]
      rw [hfac, pow_one] at h1
      exact h1
    have hP_idx : (P : Subgroup G).index = p := by
      have hmul := Subgroup.card_mul_index (P : Subgroup G)
      rw [hP_card, hcard] at hmul
      exact mul_left_cancel₀ hq.ne_zero (by linarith)
    have hsylow_dvd : Nat.card (Sylow q G) ∣ p := by
      rw [← hP_idx]
      exact P.card_dvd_index
    have hsylow_mod : Nat.card (Sylow q G) ≡ 1 [MOD q] := card_sylow_modEq_one q G
    have hsylow_le : Nat.card (Sylow q G) ≤ p := Nat.le_of_dvd hp.pos hsylow_dvd
    have hsylow_eq1 : Nat.card (Sylow q G) = 1 := by
      have hmod : Nat.card (Sylow q G) % q = 1 % q := hsylow_mod
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hsylow_le hpq), Nat.mod_eq_of_lt hq.one_lt] at hmod
      exact hmod
    have : Subsingleton (Sylow q G) := (Nat.card_eq_one_iff_unique.mp hsylow_eq1).1
    have hP_norm : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
    rcases hsimp.eq_bot_or_eq_top_of_normal (P : Subgroup G) hP_norm with hbot | htop
    · have h1 : Nat.card P = 1 := by rw [hbot]; simp
      rw [hP_card] at h1
      exact hq.ne_one h1
    · have h1 : Nat.card P = Nat.card G := by rw [htop]; simp
      rw [hP_card, hcard] at h1
      have hp1 : p = 1 := by nlinarith [hq.pos]
      exact hp.ne_one hp1
  · have : Fact p.Prime := ⟨hp⟩
    have hpg : IsPGroup p G := IsPGroup.of_card (n := 2) (by simpa [sq] using hcard)
    have : Nontrivial G := by
      rw [← Fintype.one_lt_card_iff_nontrivial, hcard']
      nlinarith [hp.two_le]
    have hz_nt : Nontrivial (Subgroup.center G) := hpg.center_nontrivial
    have hz_norm : (Subgroup.center G).Normal := inferInstance
    rcases hsimp.eq_bot_or_eq_top_of_normal (Subgroup.center G) hz_norm with hbot | htop
    · rw [hbot] at hz_nt
      exact not_nontrivial (⊥ : Subgroup G) hz_nt
    · have hcomm : ∀ x y : G, x * y = y * x := by
        intro x y
        have hx : x ∈ Subgroup.center G := htop.symm ▸ Subgroup.mem_top x
        exact (Subgroup.mem_center_iff.mp hx y).symm
      obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p (by rw [hcard']; exact dvd_mul_right p p)
      let H := Subgroup.zpowers g
      have hH_norm : H.Normal := ⟨fun x hx y => by
        rw [hcomm y x, mul_assoc, mul_inv_cancel, mul_one]; exact hx⟩
      have hH_card : Nat.card H = p := by
        rw [Nat.card_zpowers, hg]
      rcases hsimp.eq_bot_or_eq_top_of_normal H hH_norm with hbot | htop'
      · have h1 : Nat.card H = 1 := by rw [hbot]; simp
        rw [hH_card] at h1
        exact hp.ne_one h1
      · have h1 : Nat.card H = Nat.card G := by rw [htop']; simp
        rw [hH_card, hcard] at h1
        have hp1 : p = 1 := by nlinarith [hp.pos]
        exact hp.ne_one hp1
  · have : Fact p.Prime := ⟨hp⟩
    obtain ⟨P⟩ := (inferInstance : Nonempty (Sylow p G))
    have hP_card : Nat.card P = p := by
      have h1 := P.card_eq_multiplicity
      rw [hcard] at h1
      have hndvd : ¬ p ∣ q := by
        intro hd
        have hle := Nat.le_of_dvd hq.pos hd
        omega
      have hfac : (p * q).factorization p = 1 := by
        rw [Nat.factorization_mul hp.ne_zero hq.ne_zero, Finsupp.add_apply,
          hp.factorization_self, Nat.factorization_eq_zero_of_not_dvd hndvd, add_zero]
      rw [hfac, pow_one] at h1
      exact h1
    have hP_idx : (P : Subgroup G).index = q := by
      have hmul := Subgroup.card_mul_index (P : Subgroup G)
      rw [hP_card, hcard] at hmul
      exact mul_left_cancel₀ hp.ne_zero (by linarith)
    have hsylow_dvd : Nat.card (Sylow p G) ∣ q := by
      rw [← hP_idx]
      exact P.card_dvd_index
    have hsylow_mod : Nat.card (Sylow p G) ≡ 1 [MOD p] := card_sylow_modEq_one p G
    have hsylow_le : Nat.card (Sylow p G) ≤ q := Nat.le_of_dvd hq.pos hsylow_dvd
    have hsylow_eq1 : Nat.card (Sylow p G) = 1 := by
      have hmod : Nat.card (Sylow p G) % p = 1 % p := hsylow_mod
      rw [Nat.mod_eq_of_lt (lt_of_le_of_lt hsylow_le hqp), Nat.mod_eq_of_lt hp.one_lt] at hmod
      exact hmod
    have : Subsingleton (Sylow p G) := (Nat.card_eq_one_iff_unique.mp hsylow_eq1).1
    have hP_norm : (P : Subgroup G).Normal := Sylow.normal_of_subsingleton P
    rcases hsimp.eq_bot_or_eq_top_of_normal (P : Subgroup G) hP_norm with hbot | htop
    · have h1 : Nat.card P = 1 := by rw [hbot]; simp
      rw [hP_card] at h1
      exact hp.ne_one h1
    · have h1 : Nat.card P = Nat.card G := by rw [htop]; simp
      rw [hP_card, hcard] at h1
      have hq1 : q = 1 := by nlinarith [hp.pos]
      exact hq.ne_one hq1

private lemma card_prime_of_isAtom {G : Type} [Group G] [Finite G] {H : Subgroup G}
    (hH_ne : H ≠ ⊥) (hmin : ∀ K : Subgroup G, ⊥ < K → K ≤ H → K = H) :
    (Nat.card H).Prime := by
  have : Fintype H := Fintype.ofFinite H
  have hcard_gt1 : 1 < Nat.card H := by
    have hnt : Nontrivial H := (Subgroup.nontrivial_iff_ne_bot H).mpr hH_ne
    simpa [Nat.card_eq_fintype_card] using Fintype.one_lt_card_iff_nontrivial.mpr hnt
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd (Nat.ne_of_gt hcard_gt1)
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨x, hx⟩ := exists_prime_orderOf_dvd_card p (by simpa [Nat.card_eq_fintype_card] using hdvd)
  let K : Subgroup G := Subgroup.zpowers (x : G)
  have hK_le : K ≤ H := by
    rw [Subgroup.zpowers_le]
    exact x.2
  have hK_ne : K ≠ ⊥ := by
    intro hbot
    have h1 : (x : G) = 1 := by
      have : (x : G) ∈ (⊥ : Subgroup G) := hbot ▸ Subgroup.mem_zpowers (x : G)
      exact Subgroup.mem_bot.mp this
    have hx1 : x = 1 := Subtype.ext h1
    rw [hx1, orderOf_one] at hx
    exact hp.ne_one hx.symm
  have hK_eq : K = H := hmin K (bot_lt_iff_ne_bot.mpr hK_ne) hK_le
  have hcardK : Nat.card K = p := by
    rw [Nat.card_zpowers, Subgroup.orderOf_coe, hx]
  rw [← hK_eq, hcardK]
  exact hp

private theorem main_proof : type_of% @OMA.S_mo_336592.main := by
  intro G _ _ hsimp A B hA hB hAB hmid
  have hA_ne_top : A ≠ ⊤ := hA.1
  have hB_ne_top : B ≠ ⊤ := hB.1
  have hnot_le_AB : ¬ A ≤ B := by
    intro hle
    apply hB_ne_top
    rw [eq_top_iff]
    intro g _
    rcases hAB g with ⟨a, ha, b, hb, rfl⟩
    exact B.mul_mem (hle ha) hb
  have hnot_le_BA : ¬ B ≤ A := by
    intro hle
    apply hA_ne_top
    rw [eq_top_iff]
    intro g _
    rcases hAB g with ⟨a, ha, b, hb, rfl⟩
    exact A.mul_mem ha (hle hb)
  have hD_lt_A : A ⊓ B < A := lt_of_le_of_ne inf_le_left (fun h => hnot_le_AB (h ▸ inf_le_right))
  have hD_lt_B : A ⊓ B < B := lt_of_le_of_ne inf_le_right (fun h => hnot_le_BA (h ▸ inf_le_left))
  have hD_ne_bot : A ⊓ B ≠ ⊥ := by
    intro hbot
    have hA_ne_bot : A ≠ ⊥ := ne_of_gt (hbot ▸ hD_lt_A)
    have hB_ne_bot : B ≠ ⊥ := ne_of_gt (hbot ▸ hD_lt_B)
    have hA_prime : (Nat.card A).Prime := by
      refine card_prime_of_isAtom hA_ne_bot fun K hK hKA => ?_
      have hK_lt : K < ⊤ := lt_of_le_of_lt hKA (lt_top_iff_ne_top.mpr hA_ne_top)
      rcases hmid K (hbot.symm ▸ hK) hK_lt with rfl | rfl
      · rfl
      · exact absurd hKA hnot_le_BA
    have hB_prime : (Nat.card B).Prime := by
      refine card_prime_of_isAtom hB_ne_bot fun K hK hKB => ?_
      have hK_lt : K < ⊤ := lt_of_le_of_lt hKB (lt_top_iff_ne_top.mpr hB_ne_top)
      rcases hmid K (hbot.symm ▸ hK) hK_lt with rfl | rfl
      · exact absurd hKB hnot_le_AB
      · rfl
    have hbij : Function.Bijective (fun p : A × B => (p.1 : G) * (p.2 : G)) := by
      constructor
      · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ heq
        dsimp only at heq
        have h1 : (a₂ : G)⁻¹ * (a₁ : G) = (b₂ : G) * (b₁ : G)⁻¹ := by
          calc
            (a₂ : G)⁻¹ * (a₁ : G) = (a₂ : G)⁻¹ * ((a₁ : G) * (b₁ : G)) * (b₁ : G)⁻¹ := by group
            _ = (a₂ : G)⁻¹ * ((a₂ : G) * (b₂ : G)) * (b₁ : G)⁻¹ := by rw [heq]
            _ = (b₂ : G) * (b₁ : G)⁻¹ := by group
        have hmem : (a₂ : G)⁻¹ * (a₁ : G) ∈ A ⊓ B :=
          ⟨A.mul_mem (A.inv_mem a₂.2) a₁.2, h1 ▸ B.mul_mem b₂.2 (B.inv_mem b₁.2)⟩
        rw [hbot, Subgroup.mem_bot] at hmem
        have ha : a₁ = a₂ := Subtype.ext (inv_mul_eq_one.mp hmem).symm
        rw [hmem] at h1
        have hb : b₁ = b₂ := Subtype.ext (mul_inv_eq_one.mp h1.symm).symm
        exact Prod.ext ha hb
      · intro g
        rcases hAB g with ⟨a, ha, b, hb, rfl⟩
        exact ⟨(⟨a, ha⟩, ⟨b, hb⟩), rfl⟩
    have hcardG : Nat.card G = Nat.card A * Nat.card B := by
      rw [← Nat.card_prod]
      exact (Nat.card_congr (Equiv.ofBijective _ hbij)).symm
    exact not_simple_of_card_mul_prime hA_prime hB_prime hcardG hsimp
  have hnorm_eq : normalizer (A ⊓ B : Subgroup G) = A ⊓ B := by
    apply le_antisymm _ Subgroup.le_normalizer
    by_contra hnot_le
    have hlt : A ⊓ B < normalizer (A ⊓ B : Subgroup G) :=
      lt_of_le_of_ne Subgroup.le_normalizer (fun h => hnot_le h.symm.le)
    by_cases htop : normalizer ((A ⊓ B : Subgroup G) : Set G) = ⊤
    · have hnorm : (A ⊓ B).Normal := ⟨fun x hx g =>
        (Subgroup.mem_normalizer_iff.mp (htop.symm ▸ Subgroup.mem_top g) x).mp hx⟩
      rcases hsimp.eq_bot_or_eq_top_of_normal (A ⊓ B) hnorm with hbot | hDtop
      · exact hD_ne_bot hbot
      · exact hA_ne_top (eq_top_iff.mpr (hDtop ▸ inf_le_left))
    · rcases hmid _ hlt (lt_top_iff_ne_top.mpr htop) with hN_A | hN_B
      · let coreB : Subgroup G :=
          { carrier := {x : G | ∀ g : G, g * x * g⁻¹ ∈ B}
            mul_mem' := fun hx hy g => by
              have h := B.mul_mem (hx g) (hy g)
              simpa [mul_assoc] using h
            one_mem' := fun g => by simp
            inv_mem' := fun hx g => by
              have h := B.inv_mem (hx g)
              simpa [mul_assoc] using h }
        have hcoreB_norm : coreB.Normal := ⟨fun x hx y g => by
          have h := hx (g * y)
          simpa [mul_assoc] using h⟩
        have hcoreB_le : coreB ≤ B := fun x hx => by simpa using hx 1
        have hle_core : A ⊓ B ≤ coreB := by
          intro d hd g
          rcases hAB g⁻¹ with ⟨a, ha, b, hb, hab⟩
          have hg : g = b⁻¹ * a⁻¹ := by
            calc
              g = (g⁻¹)⁻¹ := (inv_inv g).symm
              _ = (a * b)⁻¹ := by rw [← hab]
              _ = b⁻¹ * a⁻¹ := mul_inv_rev a b
          have ha_inv : a⁻¹ ∈ normalizer ((A ⊓ B : Subgroup G) : Set G) := by
            rw [hN_A]; exact A.inv_mem ha
          have hconj : a⁻¹ * d * a ∈ A ⊓ B := by
            have := (Subgroup.mem_normalizer_iff.mp ha_inv d).mp hd
            simpa [inv_inv] using this
          have hcalc : g * d * g⁻¹ = b⁻¹ * (a⁻¹ * d * a) * b := by
            rw [hg]
            group
          rw [hcalc]
          exact B.mul_mem (B.mul_mem (B.inv_mem hb) hconj.2) hb
        rcases hsimp.eq_bot_or_eq_top_of_normal coreB hcoreB_norm with hbot | hctop
        · exact hD_ne_bot (le_bot_iff.mp (hbot ▸ hle_core))
        · exact hB_ne_top (eq_top_iff.mpr (hctop ▸ hcoreB_le))
      · let coreA : Subgroup G :=
          { carrier := {x : G | ∀ g : G, g * x * g⁻¹ ∈ A}
            mul_mem' := fun hx hy g => by
              have h := A.mul_mem (hx g) (hy g)
              simpa [mul_assoc] using h
            one_mem' := fun g => by simp
            inv_mem' := fun hx g => by
              have h := A.inv_mem (hx g)
              simpa [mul_assoc] using h }
        have hcoreA_norm : coreA.Normal := ⟨fun x hx y g => by
          have h := hx (g * y)
          simpa [mul_assoc] using h⟩
        have hcoreA_le : coreA ≤ A := fun x hx => by simpa using hx 1
        have hle_core : A ⊓ B ≤ coreA := by
          intro d hd g
          rcases hAB g with ⟨a, ha, b, hb, rfl⟩
          have hb_mem : b ∈ normalizer ((A ⊓ B : Subgroup G) : Set G) := by
            rw [hN_B]; exact hb
          have hconj : b * d * b⁻¹ ∈ A ⊓ B := by
            have := (Subgroup.mem_normalizer_iff.mp hb_mem d).mp hd
            simpa using this
          have hcalc : (a * b) * d * (a * b)⁻¹ = a * (b * d * b⁻¹) * a⁻¹ := by group
          rw [hcalc]
          exact A.mul_mem (A.mul_mem ha hconj.1) (A.inv_mem ha)
        rcases hsimp.eq_bot_or_eq_top_of_normal coreA hcoreA_norm with hbot | hctop
        · exact hD_ne_bot (le_bot_iff.mp (hbot ▸ hle_core))
        · exact hA_ne_top (eq_top_iff.mpr (hctop ▸ hcoreA_le))
  refine ⟨hnorm_eq, ?_⟩
  intro p hp hpg
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨P, hDP⟩ := hpg.exists_le_sylow
  refine ⟨P, le_antisymm ?_ hDP⟩
  by_contra hnot_le
  have : Group.IsNilpotent P := P.isPGroup'.isNilpotent
  let D' : Subgroup P := (A ⊓ B).subgroupOf (P : Subgroup G)
  have hD'_lt_top : D' < ⊤ := by
    rw [lt_top_iff_ne_top]
    intro htop
    apply hnot_le
    intro x hx
    have : (⟨x, hx⟩ : P) ∈ D' := htop.symm ▸ Subgroup.mem_top _
    exact this
  have hlt_norm : D' < Subgroup.normalizer (D' : Set P) :=
    (Group.normalizerCondition_of_isNilpotent (G := P)) D' hD'_lt_top
  rcases SetLike.exists_of_lt hlt_norm with ⟨x, hx_norm, hx_not⟩
  have hx_Gnorm : (x : G) ∈ normalizer (A ⊓ B : Subgroup G) := by
    rw [Subgroup.mem_normalizer_iff]
    intro d
    constructor
    · intro hd
      have h2 : x * (⟨d, hDP hd⟩ : P) * x⁻¹ ∈ D' :=
        (Subgroup.mem_normalizer_iff.mp hx_norm (⟨d, hDP hd⟩ : P)).mp hd
      exact h2
    · intro hxd
      have hx_inv_d : d ∈ (P : Subgroup G) := by
        have h1 : d = (x : G)⁻¹ * ((x : G) * d * (x : G)⁻¹) * (x : G) := by group
        rw [h1]
        exact P.mul_mem (P.mul_mem (P.inv_mem x.2) (hDP hxd)) x.2
      exact (Subgroup.mem_normalizer_iff.mp hx_norm (⟨d, hx_inv_d⟩ : P)).mpr hxd
  rw [hnorm_eq] at hx_Gnorm
  exact hx_not hx_Gnorm

end OMA_mo_336592

theorem OMA.solution : type_of% @OMA.S_mo_336592.main := OMA_mo_336592.main_proof
