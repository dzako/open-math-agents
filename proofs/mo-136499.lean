import OMAStatements.S_mo_136499
import Mathlib

namespace OMA.P_mo_136499

open Equiv Finset

theorem le_map_exists {α β : Type*} [DecidableEq β] (f : α → β) (s : Multiset α) :
    ∀ a : Multiset β, a ≤ s.map f → ∃ t ≤ s, t.map f = a := by
  induction s using Multiset.induction_on with
  | empty =>
    intro a h
    refine ⟨0, le_refl _, ?_⟩
    simpa using (Multiset.le_zero.1 (by simpa using h)).symm
  | cons x s ih =>
    intro a h
    rw [Multiset.map_cons] at h
    by_cases hx : f x ∈ a
    · obtain ⟨t, ht, he⟩ := ih (a.erase (f x)) (by
        rw [← Multiset.cons_le_cons_iff (f x), Multiset.cons_erase hx]; exact h)
      exact ⟨x ::ₘ t, Multiset.cons_le_cons x ht, by rw [Multiset.map_cons, he, Multiset.cons_erase hx]⟩
    · obtain ⟨t, ht, he⟩ := ih a ((Multiset.le_cons_of_notMem hx).1 h)
      exact ⟨t, ht.trans (Multiset.le_cons_self _ _), he⟩

variable {n : ℕ}

theorem image_eq_iff (σ : Perm (Fin n)) (a : Finset (Fin n)) :
    a.image σ = a ↔ ∀ x ∈ a, σ x ∈ a := by
  constructor
  · intro h x hx; rw [← h]; exact mem_image_of_mem _ hx
  · intro h
    apply Finset.eq_of_subset_of_card_le
    · intro y hy; obtain ⟨x, hx, rfl⟩ := mem_image.1 hy; exact h x hx
    · rw [card_image_of_injective _ σ.injective]

theorem zpow_mem (σ : Perm (Fin n)) (a : Finset (Fin n)) (h : a.image σ = a) (k : ℤ) :
    ∀ x ∈ a, (σ ^ k) x ∈ a := by
  have h1 := (image_eq_iff σ a).1 h
  have h2 : ∀ x ∈ a, σ⁻¹ x ∈ a := by
    intro x hx
    rw [← h] at hx
    obtain ⟨y, hy, rfl⟩ := mem_image.1 hx
    simpa using hy
  induction k using Int.induction_on with
  | zero => intro x hx; simpa using hx
  | succ k ih =>
    intro x hx
    rw [zpow_add_one, Perm.mul_apply]
    exact ih _ (h1 x hx)
  | pred k ih =>
    intro x hx
    rw [zpow_sub_one, Perm.mul_apply]
    exact ih _ (h2 x hx)

theorem support_sub (σ : Perm (Fin n)) (a : Finset (Fin n)) (h : a.image σ = a)
    (c : Perm (Fin n)) (hc : c ∈ σ.cycleFactorsFinset) (x : Fin n) (hxa : x ∈ a)
    (hxc : x ∈ c.support) : c.support ⊆ a := by
  rw [Perm.cycle_is_cycleOf hxc hc]
  intro y hy
  obtain ⟨⟨i, rfl⟩, _⟩ := Perm.mem_support_cycleOf_iff.1 hy
  exact zpow_mem σ a h i x hxa

theorem sizes_fwd (σ : Perm (Fin n)) (a : Finset (Fin n)) (h : a.image σ = a) :
    ∃ b ≤ σ.partition.parts, b.sum = a.card := by
  classical
  set F := σ.cycleFactorsFinset.filter (fun c => c.support ⊆ a) with hF
  have hinter : a ∩ σ.support = F.biUnion Perm.support := by
    ext x
    simp only [mem_inter, mem_biUnion, hF, mem_filter]
    constructor
    · rintro ⟨hxa, hxs⟩
      have hc : σ.cycleOf x ∈ σ.cycleFactorsFinset := Perm.cycleOf_mem_cycleFactorsFinset_iff.2 hxs
      have hxc : x ∈ (σ.cycleOf x).support :=
        Perm.mem_support_cycleOf_iff.2 ⟨Perm.SameCycle.refl _ _, hxs⟩
      exact ⟨σ.cycleOf x, ⟨hc, support_sub σ a h _ hc x hxa hxc⟩, hxc⟩
    · rintro ⟨c, ⟨hc, hca⟩, hxc⟩
      exact ⟨hca hxc, Perm.mem_cycleFactorsFinset_support_le hc hxc⟩
  have hdisj : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint c.support d.support := by
    intro c hc d hd hcd
    exact Perm.Disjoint.disjoint_support
      (Perm.cycleFactorsFinset_pairwise_disjoint σ (mem_filter.1 hc).1 (mem_filter.1 hd).1 hcd)
  have hcardF : (F.biUnion Perm.support).card = ∑ c ∈ F, c.support.card := card_biUnion hdisj
  refine ⟨F.val.map (Finset.card ∘ Perm.support) + Multiset.replicate (a \ σ.support).card 1, ?_, ?_⟩
  · rw [Perm.parts_partition]
    apply add_le_add
    · rw [Perm.cycleType_def]
      exact Multiset.map_le_map (Multiset.filter_le _ _)
    · rw [Multiset.replicate_le_replicate]
      have : a \ σ.support ⊆ univ \ σ.support := sdiff_subset_sdiff (subset_univ _) (le_refl _)
      have := card_le_card this
      rw [card_sdiff_of_subset (subset_univ _), card_univ] at this
      exact this
  · rw [Multiset.sum_add, Multiset.sum_replicate, smul_eq_mul, mul_one]
    have e1 : (F.val.map (Finset.card ∘ Perm.support)).sum = ∑ c ∈ F, c.support.card := rfl
    rw [e1, ← hcardF, ← hinter, card_inter_add_card_sdiff]

theorem sizes_bwd (σ : Perm (Fin n)) (b : Multiset ℕ) (hb : b ≤ σ.partition.parts) :
    ∃ a : Finset (Fin n), a.image σ = a ∧ a.card = b.sum := by
  classical
  set b1 := b.filter (fun k => 2 ≤ k)
  set b2 := b.filter (fun k => ¬ 2 ≤ k)
  have hb1 : b1 ≤ σ.cycleType := by
    rw [← Perm.filter_parts_partition_eq_cycleType]
    exact Multiset.filter_le_filter _ hb
  have hpart2 : σ.partition.parts.filter (fun k => ¬ 2 ≤ k) =
      Multiset.replicate (Fintype.card (Fin n) - #σ.support) 1 := by
    rw [Perm.parts_partition, Multiset.filter_add,
      Multiset.filter_eq_nil.2 (fun a ha => by
        have := Perm.two_le_of_mem_cycleType ha; omega),
      Multiset.filter_eq_self.2 (fun a ha => by
        rw [Multiset.eq_of_mem_replicate ha]; omega), zero_add]
  have hb2 : b2 ≤ Multiset.replicate (Fintype.card (Fin n) - #σ.support) 1 := by
    rw [← hpart2]; exact Multiset.filter_le_filter _ hb
  obtain ⟨j, hj, hb2e⟩ := Multiset.le_replicate_iff.1 hb2
  rw [Perm.cycleType_def] at hb1
  obtain ⟨t, ht, hte⟩ := le_map_exists _ _ _ hb1
  set F : Finset (Perm (Fin n)) := ⟨t, Multiset.nodup_of_le ht σ.cycleFactorsFinset.nodup⟩
  have hFsub : ∀ c ∈ F, c ∈ σ.cycleFactorsFinset := fun c hc => Multiset.subset_of_le ht hc
  have hjle : j ≤ (univ \ σ.support).card := by
    rw [card_sdiff_of_subset (subset_univ _), card_univ]; exact hj
  obtain ⟨J, hJ, hJc⟩ := Finset.exists_subset_card_eq hjle
  have hdisj : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint c.support d.support := by
    intro c hc d hd hcd
    exact Perm.Disjoint.disjoint_support
      (Perm.cycleFactorsFinset_pairwise_disjoint σ (hFsub c hc) (hFsub d hd) hcd)
  refine ⟨F.biUnion Perm.support ∪ J, ?_, ?_⟩
  · rw [image_eq_iff]
    intro x hx
    rcases mem_union.1 hx with hx | hx
    · obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 hx
      apply mem_union_left
      refine mem_biUnion.2 ⟨c, hc, ?_⟩
      rw [← (Perm.mem_cycleFactorsFinset_iff.1 (hFsub c hc)).2 x hxc]
      exact Perm.apply_mem_support.2 hxc
    · have : x ∉ σ.support := (mem_sdiff.1 (hJ hx)).2
      rw [Perm.notMem_support.1 this]
      exact mem_union_right _ hx
  · have hd : Disjoint (F.biUnion Perm.support) J := by
      rw [disjoint_left]
      intro x hx hxJ
      obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 hx
      exact (mem_sdiff.1 (hJ hxJ)).2 (Perm.mem_cycleFactorsFinset_support_le (hFsub c hc) hxc)
    rw [card_union_of_disjoint hd, card_biUnion hdisj, hJc]
    have e1 : ∑ c ∈ F, c.support.card = b1.sum := by
      rw [← hte]; rfl
    rw [e1, ← Multiset.filter_add_not (fun k => 2 ≤ k) b, Multiset.sum_add]
    congr 1
    show j = b2.sum
    rw [hb2e]; simp


open OMA.S_mo_136499

def Pn (σ : Perm (Fin n)) : Nat.Partition n where
  parts := σ.partition.parts
  parts_pos h := σ.partition.parts_pos h
  parts_sum := by simpa using σ.partition.parts_sum

theorem share_iff (σ τ : Perm (Fin n)) :
    ShareFixedSize σ τ ↔ ShareSubsum (Pn σ) (Pn τ) := by
  constructor
  · rintro ⟨a, b, ha, hb, h0, hn, he⟩
    obtain ⟨ba, hba, hbas⟩ := sizes_fwd σ a ha
    obtain ⟨bb, hbb, hbbs⟩ := sizes_fwd τ b hb
    exact ⟨ba, bb, hba, hbb, by omega, by omega, by omega⟩
  · rintro ⟨ba, bb, hba, hbb, h0, hn, he⟩
    obtain ⟨a, ha, hac⟩ := sizes_bwd σ ba hba
    obtain ⟨b, hb, hbc⟩ := sizes_bwd τ bb hbb
    exact ⟨a, b, ha, hb, by omega, by omega, by omega⟩

theorem parts_split (p : Nat.Partition n) :
    p.parts = p.parts.filter (fun k => 2 ≤ k) +
      Multiset.replicate (n - (p.parts.filter (fun k => 2 ≤ k)).sum) 1 := by
  have h1 : p.parts.filter (fun k => ¬ 2 ≤ k) =
      Multiset.replicate (Multiset.card (p.parts.filter (fun k => ¬ 2 ≤ k))) 1 := by
    rw [Multiset.eq_replicate]
    refine ⟨rfl, fun b hb => ?_⟩
    have := Multiset.mem_filter.1 hb
    have := p.parts_pos this.1
    omega
  have h2 := Multiset.filter_add_not (fun k => 2 ≤ k) p.parts
  have h3 : (p.parts.filter (fun k => 2 ≤ k)).sum +
      Multiset.card (p.parts.filter (fun k => ¬ 2 ≤ k)) = n := by
    have hs := p.parts_sum
    rw [← h2, Multiset.sum_add] at hs
    have : (p.parts.filter (fun k => ¬ 2 ≤ k)).sum =
        Multiset.card (p.parts.filter (fun k => ¬ 2 ≤ k)) := by
      conv_lhs => rw [h1]
      simp
    omega
  conv_lhs => rw [← h2, h1]
  congr 2
  omega

theorem fib_iff (σ : Perm (Fin n)) (p : Nat.Partition n) :
    Pn σ = p ↔ σ.cycleType = p.parts.filter (fun k => 2 ≤ k) := by
  constructor
  · rintro rfl
    exact Perm.filter_parts_partition_eq_cycleType.symm
  · intro h
    rw [Nat.Partition.ext_iff]
    show σ.partition.parts = p.parts
    rw [Perm.parts_partition, parts_split p, h, ← Perm.sum_cycleType, h]
    simp

theorem z_eq (p : Nat.Partition n) :
    (∏ k ∈ p.parts.toFinset, k ^ p.parts.count k * (p.parts.count k).factorial) =
      (n - (p.parts.filter (fun k => 2 ≤ k)).sum).factorial *
        (p.parts.filter (fun k => 2 ≤ k)).prod *
        ∏ k ∈ (p.parts.filter (fun k => 2 ≤ k)).toFinset,
          ((p.parts.filter (fun k => 2 ≤ k)).count k).factorial := by
  set m := p.parts.filter (fun k => 2 ≤ k) with hm
  set c := n - m.sum
  have hp : p.parts = m + Multiset.replicate c 1 := parts_split p
  rw [prod_mul_distrib, ← Finset.prod_multiset_count]
  have hprod : p.parts.prod = m.prod := by rw [hp]; simp
  rw [hprod]
  have h1m : (1 : ℕ) ∉ m.toFinset := by
    intro h
    have := (Multiset.mem_filter.1 (Multiset.mem_toFinset.1 h)).2
    omega
  have hsub : p.parts.toFinset ⊆ insert 1 m.toFinset := by
    intro k hk
    rw [hp, Multiset.toFinset_add] at hk
    rcases mem_union.1 hk with hk | hk
    · exact mem_insert_of_mem hk
    · have := Multiset.eq_of_mem_replicate (Multiset.mem_toFinset.1 hk)
      rw [this]; exact mem_insert_self _ _
  rw [prod_subset hsub (fun k _ hk => by
    rw [Multiset.count_eq_zero.2 (fun h => hk (Multiset.mem_toFinset.2 h))]; rfl)]
  rw [prod_insert h1m]
  have hc1 : p.parts.count 1 = c := by
    rw [hp, Multiset.count_add, Multiset.count_replicate_self,
      Multiset.count_eq_zero.2 (fun h => h1m (Multiset.mem_toFinset.2 h)), zero_add]
  rw [hc1]
  have hrest : ∀ k ∈ m.toFinset, p.parts.count k = m.count k := by
    intro k hk
    rw [hp, Multiset.count_add, Multiset.count_replicate]
    have : (1 : ℕ) ≠ k := fun h => h1m (h ▸ hk)
    simp [this]
  rw [prod_congr rfl (fun k hk => by rw [hrest k hk])]
  ring

theorem fib_card (p : Nat.Partition n) :
    ((univ.filter (fun σ : Perm (Fin n) => Pn σ = p)).card : ℚ) =
      (n.factorial : ℚ) * cycleTypeWeight p := by
  classical
  set m := p.parts.filter (fun k => 2 ≤ k) with hm
  have hfil : univ.filter (fun σ : Perm (Fin n) => Pn σ = p) =
      univ.filter (fun σ : Perm (Fin n) => σ.cycleType = m) := by
    ext σ; simp [fib_iff, hm]
  have hcond : m.sum ≤ Fintype.card (Fin n) ∧ ∀ a ∈ m, 2 ≤ a := by
    refine ⟨?_, fun a ha => (Multiset.mem_filter.1 ha).2⟩
    have hs := p.parts_sum
    obtain ⟨u, hu⟩ := Multiset.le_iff_exists_add.1 (show m ≤ p.parts from Multiset.filter_le _ _)
    rw [hu, Multiset.sum_add] at hs
    rw [Fintype.card_fin]
    omega
  have key := Perm.card_of_cycleType_mul_eq (Fin n) m
  rw [if_pos hcond, Fintype.card_fin] at key
  rw [hfil]
  unfold cycleTypeWeight
  simp only
  rw [z_eq p]
  have hzN : (n - m.sum).factorial * m.prod * ∏ k ∈ m.toFinset, (m.count k).factorial ≠ 0 := by
    have : 0 < m.prod := Multiset.prod_pos (fun a ha => by
      have := (Multiset.mem_filter.1 ha).2; omega)
    positivity
  rw [mul_one_div, eq_div_iff (by exact_mod_cast hzN)]
  exact_mod_cast key

theorem sum_perm (G : Nat.Partition n → ℚ) :
    ∑ σ : Perm (Fin n), G (Pn σ) =
      ∑ p : Nat.Partition n, (n.factorial : ℚ) * cycleTypeWeight p * G p := by
  classical
  rw [← Finset.sum_fiberwise (univ : Finset (Perm (Fin n))) Pn (fun σ => G (Pn σ))]
  refine Finset.sum_congr rfl (fun p _ => ?_)
  rw [Finset.sum_congr rfl (fun σ hσ => by rw [(mem_filter.1 hσ).2]), sum_const, nsmul_eq_mul,
    fib_card]

end OMA.P_mo_136499

open OMA.P_mo_136499 Finset in
theorem OMA.solution : type_of% @OMA.S_mo_136499.main := by
  intro n hn
  classical
  have hfact : (n.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos n).ne'
  rw [div_eq_iff (pow_ne_zero 2 hfact)]
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  have e1 : ((univ.filter (fun pair : Equiv.Perm (Fin n) × Equiv.Perm (Fin n) =>
      ¬ OMA.S_mo_136499.ShareFixedSize pair.1 pair.2)).card : ℚ) =
      ∑ σ : Equiv.Perm (Fin n), ∑ τ : Equiv.Perm (Fin n),
        (if OMA.S_mo_136499.ShareSubsum (Pn σ) (Pn τ) then 0 else 1) := by
    rw [card_filter, Nat.cast_sum, ← univ_product_univ, sum_product]
    refine sum_congr rfl (fun σ _ => sum_congr rfl (fun τ _ => ?_))
    rw [share_iff]
    split_ifs <;> rfl
  rw [e1]
  rw [sum_perm (fun p => ∑ τ : Equiv.Perm (Fin n),
    (if OMA.S_mo_136499.ShareSubsum p (Pn τ) then (0 : ℚ) else 1))]
  have inner : ∀ p : Nat.Partition n, (∑ τ : Equiv.Perm (Fin n),
      (if OMA.S_mo_136499.ShareSubsum p (Pn τ) then (0 : ℚ) else 1)) =
      ∑ q, (n.factorial : ℚ) * OMA.S_mo_136499.cycleTypeWeight q *
        (if OMA.S_mo_136499.ShareSubsum p q then 0 else 1) :=
    fun p => sum_perm (fun q => if OMA.S_mo_136499.ShareSubsum p q then (0 : ℚ) else 1)
  simp_rw [inner]
  unfold OMA.S_mo_136499.partitionProbability
  rw [sum_mul]
  refine sum_congr rfl (fun p _ => ?_)
  rw [mul_sum, sum_mul]
  refine sum_congr rfl (fun q _ => ?_)
  split_ifs <;> ring
