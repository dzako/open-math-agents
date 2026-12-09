import OMAReductions.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R1_H2_R3

/-!
# Proof of Erdos142.erdos_142.variants.lower.R3.H2.R3.H1.R1.H2.R1.H2.R3.H1

Lifting `E ⊆ ZMod p` via `x ↦ x.val + 1` produces a subset `S ⊆ Finset.Icc 1 p` of
cardinality `E.card`. Any non-trivial `k`-term arithmetic progression in `S` has
common difference `0 < d < p`, hence projects modulo `p` to a non-trivial `k`-AP in `E`.
-/

open scoped Classical

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R3_H2_R3_H1_R1_H2_R1_H2_R3.H1 := by
  intro k p hk hp E hE
  have : NeZero p := ⟨hp.ne'⟩
  let f : ZMod p → ℕ := fun x => x.val + 1
  have hf_inj : Function.Injective f := fun x y h =>
    ZMod.val_injective p (Nat.succ.inj h)
  let S : Finset ℕ := E.image f
  have hS_card : S.card = E.card := Finset.card_image_of_injective E hf_inj
  have hS_sub : S ⊆ Finset.Icc 1 p := by
    intro m hm
    rcases Finset.mem_image.mp hm with ⟨x, _, rfl⟩
    exact Finset.mem_Icc.mpr ⟨Nat.succ_pos _, Nat.succ_le_of_lt x.val_lt⟩
  have hS_free : (S : Set ℕ).IsAPOfLengthFree k := by
    intro t ht ⟨a, d, hcard, hteq⟩
    exfalso
    have h0mem : a ∈ t := by
      rw [hteq]
      exact ⟨0, by exact_mod_cast (show 0 < k by omega), by simp⟩
    have h1mem : a + d ∈ t := by
      rw [hteq]
      exact ⟨1, by exact_mod_cast (show 1 < k by omega), by simp⟩
    have hd_ne : d ≠ 0 := by
      intro hd0
      have htsub : t ⊆ {a} := by
        rw [hteq]
        rintro _ ⟨n, _, rfl⟩
        simp [hd0]
      have htle : ENat.card t ≤ 1 := by
        calc ENat.card t ≤ ENat.card ({a} : Set ℕ) :=
              ENat.card_le_card_of_injective (Set.inclusion_injective htsub)
          _ = 1 := by simp
      rw [hcard] at htle
      have hk1 : ((1 : ℕ) : ℕ∞) < (k : ℕ∞) := by exact_mod_cast (show 1 < k by omega)
      exact not_lt_of_ge htle hk1
    have ha_icc : a ∈ Finset.Icc 1 p := hS_sub (Finset.mem_coe.mp (ht h0mem))
    have had_icc : a + d ∈ Finset.Icc 1 p := hS_sub (Finset.mem_coe.mp (ht h1mem))
    have ha_ge1 : 1 ≤ a := (Finset.mem_Icc.mp ha_icc).1
    have had_lep : a + d ≤ p := (Finset.mem_Icc.mp had_icc).2
    have hd_ltp : d < p := by omega
    have hd_zmod : (d : ZMod p) ≠ 0 := by
      intro h0
      have hdvd : p ∣ d := (ZMod.natCast_eq_zero_iff d p).mp h0
      have := Nat.le_of_dvd (by omega) hdvd
      omega
    apply hE
    refine ⟨((a - 1 : ℕ) : ZMod p), (d : ZMod p), hd_zmod, ?_⟩
    intro i hi
    have himem : a + i * d ∈ t := by
      rw [hteq]
      exact ⟨i, by exact_mod_cast hi, by simp [smul_eq_mul]⟩
    have hiS : a + i * d ∈ S := Finset.mem_coe.mp (ht himem)
    rcases Finset.mem_image.mp hiS with ⟨x, hxE, hxeq⟩
    have hval : x.val = (a - 1) + i * d := by
      dsimp only [f] at hxeq
      omega
    have hcast : ((a - 1 : ℕ) : ZMod p) + (i : ZMod p) * (d : ZMod p) = x := by
      have h1 : (((a - 1) + i * d : ℕ) : ZMod p) = (x.val : ZMod p) := congrArg Nat.cast hval.symm
      rw [ZMod.natCast_zmod_val] at h1
      simpa [Nat.cast_add, Nat.cast_mul] using h1
    rw [hcast]
    exact hxE
  rw [← hS_card]
  unfold Erdos142.r Set.IsAPOfLengthFree.maxCard
  apply le_csSup
  · refine ⟨p, ?_⟩
    rintro m ⟨S', hS'sub, _, rfl⟩
    calc S'.card ≤ (Finset.Icc 1 p).card := Finset.card_le_card hS'sub
      _ = p := by simp
  · exact ⟨S, hS_sub, hS_free, rfl⟩
