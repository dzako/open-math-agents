import OMAReductions.R_oeis_a103794_R2

open Polynomial in
theorem OMA.solution : OMA.R_oeis_a103794_R2.H1 := by
  intro p q hp _
  classical
  have hq : q.Prime := Fact.out
  have hpos : 0 < p := hp.pos
  split_ifs with hd
  · have hcard : Fintype.card (ZMod q)ˣ = q - 1 := ZMod.card_units q
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨g, hg⟩ := exists_prime_orderOf_dvd_card p (hcard ▸ hd)
    have hζ : IsPrimitiveRoot ((g : (ZMod q)ˣ) : ZMod q) p :=
      IsPrimitiveRoot.coe_units_iff.mpr (hg ▸ IsPrimitiveRoot.orderOf g)
    have hR := hζ.card_nthRootsFinset
    have h1 : (1 : ZMod q) ∈ nthRootsFinset p (1 : ZMod q) := by
      rw [mem_nthRootsFinset hpos]; simp
    rw [show p - 1 = ((nthRootsFinset p (1 : ZMod q)).erase 1).card by
      rw [Finset.card_erase_of_mem h1, hR]]
    refine Finset.card_nbij' (fun x => 1 + x⁻¹) (fun y => (y - 1)⁻¹) ?_ ?_ ?_ ?_
    · intro x hx
      have hx' := (Finset.mem_filter.mp (Finset.mem_coe.mp hx)).2
      have hx0 : x ≠ 0 := by rintro rfl; simp [hp.ne_zero] at hx'
      simp only [Finset.mem_coe, Finset.mem_erase, mem_nthRootsFinset hpos]
      exact ⟨by simpa using inv_ne_zero hx0, (OMA.R_oeis_a103794_R2.ratio_pow hx0).1 hx'⟩
    · intro y hy
      simp only [Finset.mem_coe, Finset.mem_erase, mem_nthRootsFinset hpos] at hy
      have hy1 : y - 1 ≠ 0 := sub_ne_zero.mpr hy.1
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
      rw [OMA.R_oeis_a103794_R2.ratio_pow (inv_ne_zero hy1), inv_inv]
      simpa using hy.2
    · intro x hx
      simp
    · intro y hy
      simp
  · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro x _ hx
    apply hd
    have hr := OMA.R_oeis_a103794_R2.root_to_primitive hp hx
    have hn : (1 + x⁻¹ : ZMod q) ≠ 0 := by
      intro hz
      have ht := hr.pow_eq_one
      simp [hz, hp.ne_zero] at ht
    exact hr.eq_orderOf ▸ ZMod.orderOf_dvd_card_sub_one hn
