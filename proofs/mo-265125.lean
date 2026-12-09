import OMAStatements.S_mo_265125

namespace OMA.S_mo_265125_Proof

private def jumpSet (n r : ℕ) (S : Finset ℕ) : Finset (ZMod (n + 1)) :=
  let pos := S.image (fun d : ℕ => (d : ZMod (n + 1)))
  let neg := S.image (fun d : ℕ => -(d : ZMod (n + 1)))
  if r % 2 = 1 then pos ∪ neg ∪ {((n / 2 + 1 : ℕ) : ZMod (n + 1))} else pos ∪ neg

private lemma cast_zmod_inj {n d₁ d₂ : ℕ} (h1 : d₁ < n + 1) (h2 : d₂ < n + 1)
    (heq : (d₁ : ZMod (n + 1)) = (d₂ : ZMod (n + 1))) : d₁ = d₂ := by
  have hv := congrArg ZMod.val heq
  rwa [ZMod.val_natCast_of_lt h1, ZMod.val_natCast_of_lt h2] at hv

private lemma cast_ne_neg_cast {n d₁ d₂ : ℕ} (h1a : 1 ≤ d₁) (h1b : d₁ ≤ n / 2)
    (h2a : 1 ≤ d₂) (h2b : d₂ ≤ n / 2) :
    (d₁ : ZMod (n + 1)) ≠ -(d₂ : ZMod (n + 1)) := by
  intro h
  have hsum : ((d₁ + d₂ : ℕ) : ZMod (n + 1)) = 0 := by
    push_cast
    rw [h, neg_add_cancel]
  have hdvd : n + 1 ∣ d₁ + d₂ := (ZMod.natCast_eq_zero_iff (d₁ + d₂) (n + 1)).mp hsum
  have hpos : 0 < d₁ + d₂ := by omega
  have hlt : d₁ + d₂ < n + 1 := by omega
  have hle : n + 1 ≤ d₁ + d₂ := Nat.le_of_dvd hpos hdvd
  omega

private lemma cast_ne_anti {n d : ℕ} (h1 : 1 ≤ d) (h2 : d ≤ n / 2) :
    (d : ZMod (n + 1)) ≠ ((n / 2 + 1 : ℕ) : ZMod (n + 1)) := by
  intro h
  have heq := cast_zmod_inj (by omega) (by omega) h
  omega

private lemma neg_cast_ne_anti {n d : ℕ} (hn : n % 2 = 1) (h1 : 1 ≤ d) (h2 : d ≤ n / 2) :
    -(d : ZMod (n + 1)) ≠ ((n / 2 + 1 : ℕ) : ZMod (n + 1)) := by
  intro h
  have hsum : ((d + (n / 2 + 1) : ℕ) : ZMod (n + 1)) = 0 := by
    rw [Nat.cast_add, ← h, add_neg_cancel]
  have hdvd : n + 1 ∣ d + (n / 2 + 1) := (ZMod.natCast_eq_zero_iff _ (n + 1)).mp hsum
  have hpos : 0 < d + (n / 2 + 1) := by omega
  have hlt : d + (n / 2 + 1) < n + 1 := by omega
  have hle : n + 1 ≤ d + (n / 2 + 1) := Nat.le_of_dvd hpos hdvd
  omega

private lemma neg_anti {n : ℕ} (hn : n % 2 = 1) :
    -(((n / 2 + 1 : ℕ) : ZMod (n + 1))) = ((n / 2 + 1 : ℕ) : ZMod (n + 1)) := by
  have hsum : (((n / 2 + 1) + (n / 2 + 1) : ℕ) : ZMod (n + 1)) = 0 := by
    have heq : (n / 2 + 1) + (n / 2 + 1) = n + 1 := by omega
    rw [heq, ZMod.natCast_self]
  rw [Nat.cast_add] at hsum
  exact eq_of_sub_eq_zero (by linear_combination -hsum)

private lemma jumpSet_zero_not_mem {n r : ℕ} {S : Finset ℕ}
    (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0)) (hS : S ⊆ Finset.Icc 1 (n / 2)) :
    (0 : ZMod (n + 1)) ∉ jumpSet n r S := by
  have hnotpos : (0 : ZMod (n + 1)) ∉ S.image (fun d : ℕ => (d : ZMod (n + 1))) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro d hd h0
    have hdI := Finset.mem_Icc.mp (hS hd)
    have := cast_zmod_inj (n := n) (d₁ := d) (d₂ := 0) (by omega) (by omega) (by simpa using h0)
    omega
  have hnotneg : (0 : ZMod (n + 1)) ∉ S.image (fun d : ℕ => -(d : ZMod (n + 1))) := by
    simp only [Finset.mem_image, not_exists, not_and]
    intro d hd h0
    have hdI := Finset.mem_Icc.mp (hS hd)
    have h0' : (d : ZMod (n + 1)) = 0 := neg_eq_zero.mp h0
    have := cast_zmod_inj (n := n) (d₁ := d) (d₂ := 0) (by omega) (by omega) (by simpa using h0')
    omega
  unfold jumpSet
  split_ifs with hr
  · have hn : n % 2 = 1 := by omega
    simp only [Finset.mem_union, Finset.mem_singleton, not_or]
    refine ⟨⟨hnotpos, hnotneg⟩, ?_⟩
    intro h0
    have := cast_zmod_inj (n := n) (d₁ := 0) (d₂ := n / 2 + 1) (by omega) (by omega) (by simpa using h0)
    omega
  · simp only [Finset.mem_union, not_or]
    exact ⟨hnotpos, hnotneg⟩

private lemma jumpSet_neg_mem {n r : ℕ} {S : Finset ℕ} (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    {x : ZMod (n + 1)} (hx : x ∈ jumpSet n r S) : -x ∈ jumpSet n r S := by
  unfold jumpSet at hx ⊢
  split_ifs at hx ⊢ with hr
  · have hn : n % 2 = 1 := by omega
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx ⊢
    rcases hx with (⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩) | rfl
    · exact Or.inl (Or.inr ⟨d, hd, rfl⟩)
    · exact Or.inl (Or.inl ⟨d, hd, (neg_neg _).symm⟩)
    · exact Or.inr (neg_anti hn)
  · simp only [Finset.mem_union, Finset.mem_image] at hx ⊢
    rcases hx with ⟨d, hd, rfl⟩ | ⟨d, hd, rfl⟩
    · exact Or.inr ⟨d, hd, rfl⟩
    · exact Or.inl ⟨d, hd, (neg_neg _).symm⟩

private lemma jumpSet_card {n r : ℕ} {S : Finset ℕ} (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (hS : S ⊆ Finset.Icc 1 (n / 2)) (hcard : S.card = r / 2) :
    (jumpSet n r S).card = r := by
  have hpos_card : (S.image (fun d : ℕ => (d : ZMod (n + 1)))).card = S.card := by
    apply Finset.card_image_of_injOn
    intro d₁ hd₁ d₂ hd₂ h
    have h1 := Finset.mem_Icc.mp (hS hd₁)
    have h2 := Finset.mem_Icc.mp (hS hd₂)
    exact cast_zmod_inj (by omega) (by omega) h
  have hneg_card : (S.image (fun d : ℕ => -(d : ZMod (n + 1)))).card = S.card := by
    apply Finset.card_image_of_injOn
    intro d₁ hd₁ d₂ hd₂ h
    have h1 := Finset.mem_Icc.mp (hS hd₁)
    have h2 := Finset.mem_Icc.mp (hS hd₂)
    exact cast_zmod_inj (by omega) (by omega) (neg_inj.mp h)
  have hdisj : Disjoint (S.image (fun d : ℕ => (d : ZMod (n + 1))))
      (S.image (fun d : ℕ => -(d : ZMod (n + 1)))) := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rcases Finset.mem_image.mp hx1 with ⟨d₁, hd₁, rfl⟩
    rcases Finset.mem_image.mp hx2 with ⟨d₂, hd₂, hEq⟩
    have h1 := Finset.mem_Icc.mp (hS hd₁)
    have h2 := Finset.mem_Icc.mp (hS hd₂)
    exact cast_ne_neg_cast h1.1 h1.2 h2.1 h2.2 hEq.symm
  unfold jumpSet
  split_ifs with hr
  · have hn : n % 2 = 1 := by omega
    have hdisj2 : Disjoint (S.image (fun d : ℕ => (d : ZMod (n + 1))) ∪
        S.image (fun d : ℕ => -(d : ZMod (n + 1)))) {((n / 2 + 1 : ℕ) : ZMod (n + 1))} := by
      rw [Finset.disjoint_singleton_right]
      simp only [Finset.mem_union, Finset.mem_image, not_or, not_exists, not_and]
      refine ⟨fun d hd h => ?_, fun d hd h => ?_⟩
      · have h1 := Finset.mem_Icc.mp (hS hd)
        exact cast_ne_anti h1.1 h1.2 h
      · have h1 := Finset.mem_Icc.mp (hS hd)
        exact neg_cast_ne_anti hn h1.1 h1.2 h
    rw [Finset.card_union_of_disjoint hdisj2, Finset.card_union_of_disjoint hdisj,
        hpos_card, hneg_card, Finset.card_singleton, hcard]
    omega
  · rw [Finset.card_union_of_disjoint hdisj, hpos_card, hneg_card, hcard]
    omega

private lemma mem_jumpSet_iff {n r : ℕ} {S : Finset ℕ} (hpar : ¬ (r % 2 = 1 ∧ n % 2 = 0))
    (hS : S ⊆ Finset.Icc 1 (n / 2)) {d : ℕ} (hd1 : 1 ≤ d) (hd2 : d ≤ n / 2) :
    (d : ZMod (n + 1)) ∈ jumpSet n r S ↔ d ∈ S := by
  constructor
  · intro hx
    unfold jumpSet at hx
    split_ifs at hx with hr
    · have hn : n % 2 = 1 := by omega
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_singleton] at hx
      rcases hx with (⟨d', hd', hEq⟩ | ⟨d', hd', hEq⟩) | hEq
      · have h' := Finset.mem_Icc.mp (hS hd')
        have := cast_zmod_inj (by omega) (by omega) hEq
        rwa [← this]
      · have h' := Finset.mem_Icc.mp (hS hd')
        exact False.elim (cast_ne_neg_cast hd1 hd2 h'.1 h'.2 hEq.symm)
      · exact False.elim (cast_ne_anti hd1 hd2 hEq)
    · simp only [Finset.mem_union, Finset.mem_image] at hx
      rcases hx with ⟨d', hd', hEq⟩ | ⟨d', hd', hEq⟩
      · have h' := Finset.mem_Icc.mp (hS hd')
        have := cast_zmod_inj (by omega) (by omega) hEq
        rwa [← this]
      · have h' := Finset.mem_Icc.mp (hS hd')
        exact False.elim (cast_ne_neg_cast hd1 hd2 h'.1 h'.2 hEq.symm)
  · intro hd
    unfold jumpSet
    split_ifs <;> simp only [Finset.mem_union, Finset.mem_image]
    · exact Or.inl (Or.inl ⟨d, hd, rfl⟩)
    · exact Or.inl ⟨d, hd, rfl⟩

private lemma main_proof : ∀ n r : ℕ,
    (if r % 2 = 1 ∧ n % 2 = 0 then 0 else (n / 2).choose (r / 2)) ≤
      Nat.card (OMA.S_mo_265125.RegularGraphs n r) := by
  intro n r
  split_ifs with hpar
  · exact Nat.zero_le _
  · let Sset : Finset (Finset ℕ) := (Finset.Icc 1 (n / 2)).powersetCard (r / 2)
    have hScard : Sset.card = (n / 2).choose (r / 2) := by
      simp [Sset, Finset.card_powersetCard, Nat.card_Icc]
    let mkGraph : Sset → OMA.S_mo_265125.RegularGraphs n r := fun S =>
      have hSsub : S.1 ⊆ Finset.Icc 1 (n / 2) := (Finset.mem_powersetCard.mp S.2).1
      have hSlen : S.1.card = r / 2 := (Finset.mem_powersetCard.mp S.2).2
      let G : SimpleGraph (ZMod (n + 1)) :=
        { Adj := fun u v => v - u ∈ jumpSet n r S.1
          symm := ⟨fun u v huv => by
            have : u - v = -(v - u) := by ring
            rw [this]
            exact jumpSet_neg_mem hpar huv⟩
          loopless := ⟨fun u hu => by
            rw [sub_self] at hu
            exact jumpSet_zero_not_mem hpar hSsub hu⟩ }
      have hreg : ∀ v : ZMod (n + 1), (G.neighborSet v).ncard = r := by
        intro v
        have hset : G.neighborSet v = ((jumpSet n r S.1).image (fun x => v + x) : Set (ZMod (n + 1))) := by
          ext w
          simp only [SimpleGraph.mem_neighborSet, G, Finset.coe_image, Set.mem_image, Finset.mem_coe]
          constructor
          · intro h
            exact ⟨w - v, h, by ring⟩
          · rintro ⟨x, hx, rfl⟩
            simpa using hx
        rw [hset, Set.ncard_coe_finset, Finset.card_image_of_injective _ (add_right_injective v)]
        exact jumpSet_card hpar hSsub hSlen
      ⟨G, hreg⟩
    have hinj : Function.Injective mkGraph := by
      intro S₁ S₂ hEq
      have hG : (mkGraph S₁).1 = (mkGraph S₂).1 := congrArg Subtype.val hEq
      ext d
      have h1sub := (Finset.mem_powersetCard.mp S₁.2).1
      have h2sub := (Finset.mem_powersetCard.mp S₂.2).1
      by_cases hd : d ∈ Finset.Icc 1 (n / 2)
      · have hd' := Finset.mem_Icc.mp hd
        have hadj : (mkGraph S₁).1.Adj 0 (d : ZMod (n + 1)) ↔ (mkGraph S₂).1.Adj 0 (d : ZMod (n + 1)) := by
          rw [hG]
        have h1 : (mkGraph S₁).1.Adj 0 (d : ZMod (n + 1)) ↔ d ∈ S₁.1 := by
          change ((d : ZMod (n + 1)) - 0) ∈ jumpSet n r S₁.1 ↔ d ∈ S₁.1
          rw [sub_zero]
          exact mem_jumpSet_iff hpar h1sub hd'.1 hd'.2
        have h2 : (mkGraph S₂).1.Adj 0 (d : ZMod (n + 1)) ↔ d ∈ S₂.1 := by
          change ((d : ZMod (n + 1)) - 0) ∈ jumpSet n r S₂.1 ↔ d ∈ S₂.1
          rw [sub_zero]
          exact mem_jumpSet_iff hpar h2sub hd'.1 hd'.2
        exact h1.symm.trans (hadj.trans h2)
      · constructor <;> intro hmem
        · exact False.elim (hd (h1sub hmem))
        · exact False.elim (hd (h2sub hmem))
    have hfin : Finite (OMA.S_mo_265125.RegularGraphs n r) := by
      unfold OMA.S_mo_265125.RegularGraphs
      infer_instance
    rw [← hScard, ← Fintype.card_coe, ← Nat.card_eq_fintype_card]
    exact Nat.card_le_card_of_injective mkGraph hinj

end OMA.S_mo_265125_Proof

theorem OMA.solution : type_of% @OMA.S_mo_265125.main :=
  OMA.S_mo_265125_Proof.main_proof
