import OMAReductions.R_erdos_1155_R1
import Mathlib

open OMA.S_erdos_1155 Finset Filter

variable {n : ℕ}

private theorem smaller {E : Finset (Sym2 (Fin n))} {t : Finset (Fin n)} (ht : t ∈ triangles E) :
    (E \ t.sym2).card < E.card ∧ triangles (E \ t.sym2) ⊆ (triangles E).erase t := by
  obtain ⟨hc,hs⟩ := Finset.mem_filter.mp ht
  have hc3 := (Finset.mem_powersetCard.mp hc).2
  obtain ⟨x,hx,y,hy,ne⟩ := Finset.one_lt_card.mp (show 1 < t.card by omega)
  have he := hs x hx y hy ne
  have hm : s(x,y) ∈ t.sym2 := by simp [hx,hy]
  constructor
  · apply Finset.card_lt_card
    exact ⟨Finset.sdiff_subset,fun h => (Finset.mem_sdiff.mp (h he)).2 hm⟩
  · intro u hu
    obtain ⟨hu',hu''⟩ := Finset.mem_filter.mp hu
    refine Finset.mem_erase.mpr ⟨?_,Finset.mem_filter.mpr ⟨hu',?_⟩⟩
    · rintro rfl
      exact (Finset.mem_sdiff.mp (hu'' x hx y hy ne)).2 hm
    · intro a ha b hb hn
      exact (Finset.mem_sdiff.mp (hu'' a ha b hb hn)).1

private theorem next_size {E : Finset (Sym2 (Fin n))} {t : Finset (Fin n)} {r : ℕ}
    (h : (triangles E).card ≤ r+1) (ht : t ∈ triangles E) :
    (triangles (E \ t.sym2)).card ≤ r := by
  have a := Finset.card_le_card (smaller ht).2
  rw [Finset.card_erase_of_mem ht] at a
  omega

private def mix (r : ℕ) (E : Finset (Sym2 (Fin n))) (f : Finset (Sym2 (Fin n)) → ℚ) : ℚ :=
  (((r:ℚ)+1-(triangles E).card)*f E + ∑ t ∈ triangles E, f (E \ t.sym2))/((r:ℚ)+1)

private theorem mix_mono {r : ℕ} (E : Finset (Sym2 (Fin n))) (h : (triangles E).card ≤ r+1)
    {f g : Finset (Sym2 (Fin n)) → ℚ}
    (hfg : ∀ U, (triangles U).card ≤ r → f U ≤ g U) : mix r E f ≤ mix r E g := by
  apply div_le_div_of_nonneg_right _ (by positivity)
  apply add_le_add
  · by_cases hi : (triangles E).card ≤ r
    · have hq : ((triangles E).card:ℚ) ≤ r := by exact_mod_cast hi
      exact mul_le_mul_of_nonneg_left (hfg E hi) (by linarith)
    · have he : (triangles E).card = r+1 := by omega
      simp [he]
  · exact sum_le_sum (fun t ht => hfg _ (next_size h ht))

private theorem mix_sub (r : ℕ) (E : Finset (Sym2 (Fin n)))
    (f g : Finset (Sym2 (Fin n)) → ℚ) :
    mix r E (fun U => f U - g U) = mix r E f - mix r E g := by
  unfold mix
  rw [Finset.sum_sub_distrib,mul_sub]
  ring

private def w (E : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) : ℚ :=
  E.card - ((E \ t.sym2).card:ℚ)

private def B (E : Finset (Sym2 (Fin n))) : ℚ := ∑ t ∈ triangles E, w E t

private theorem w_pos (E : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) : 0 ≤ w E t := by
  unfold w
  exact sub_nonneg.mpr (by exact_mod_cast Finset.card_le_card (Finset.sdiff_subset (s := E) (t := t.sym2)))

private theorem hit (E : Finset (Sym2 (Fin n))) (t : Finset (Fin n)) (ht : t ∈ triangles E) :
    B (E \ t.sym2) ≤ B E - w E t := by
  have ide (U : Finset (Sym2 (Fin n))) (v : Finset (Fin n)) :
      w U v = (U ∩ v.sym2).card := by
    unfold w
    apply sub_eq_iff_eq_add.mpr
    rw [add_comm]
    exact_mod_cast (Finset.card_sdiff_add_card_inter U v.sym2).symm
  have le : B (E \ t.sym2) ≤ ∑ v ∈ (triangles E).erase t, w E v := by
    apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg (smaller ht).2
      (fun i _ _ => w_pos E i))
    apply Finset.sum_le_sum
    intro v hv
    rw [ide,ide]
    exact_mod_cast Finset.card_le_card (Finset.inter_subset_inter Finset.sdiff_subset
      (Finset.Subset.refl _))
  exact le_sub_iff_add_le.mpr ((add_le_add_left le _).trans_eq
    (Finset.sum_erase_add _ (w E) ht))

private theorem decrease (r : ℕ) (E : Finset (Sym2 (Fin n))) (hr : 0 < r) :
    mix r E (fun U => B U / (r:ℚ)) ≤ B E / ((r:ℚ)+1) := by
  unfold mix
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Finset.sum_div,← mul_div_assoc,← add_div,div_le_iff₀ (by positivity)]
  have l := Finset.sum_le_sum (s := triangles E) (fun t ht => hit E t ht)
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul] at l
  change _ ≤ _ - B E at l
  linarith

private theorem initial (r : ℕ) (E : Finset (Sym2 (Fin n))) :
    (E.card:ℚ) - mix r E (fun U => U.card) = B E / ((r:ℚ)+1) := by
  unfold mix B w
  rw [Finset.sum_sub_distrib,Finset.sum_const,nsmul_eq_mul]
  field_simp
  ring

theorem OMA.solution : OMA.R_erdos_1155_R1.H2 := by
  intro n F base step
  let G (k r : ℕ) (E : Finset (Sym2 (Fin n))) := F k r E - F (k+1) r E
  have gstep (k r : ℕ) (E : Finset (Sym2 (Fin n))) :
      G (k+1) (r+1) E = mix r E (G k r) := by
    unfold G
    rw [step,step]
    exact (mix_sub r E (F k r) (F (k+1) r)).symm
  have init (r : ℕ) (E : Finset (Sym2 (Fin n))) :
      G 0 (r+1) E = B E / ((r:ℚ)+1) := by
    unfold G
    rw [step]
    simp only [base]
    exact initial r E
  have all (k r : ℕ) (E : Finset (Sym2 (Fin n))) (h : (triangles E).card ≤ r)
      (hk : k < r) : 0 ≤ G k r E ∧ (k+1 < r → G (k+1) r E ≤ G k r E) := by
    induction k generalizing r E with
    | zero =>
      cases r with
      | zero => omega
      | succ r =>
        rw [init]
        refine ⟨div_nonneg (sum_nonneg fun t _ => w_pos E t) (by positivity),?_⟩
        intro hr
        rw [gstep]
        have e : G 0 r = fun U => B U / (r:ℚ) := by
          funext U
          cases r with
          | zero => omega
          | succ r => rw [init,Nat.cast_succ]
        rw [e]
        exact decrease _ _ (by omega)
    | succ k ih =>
      cases r with
      | zero => omega
      | succ r =>
        rw [gstep]
        constructor
        · have hz : mix r E (fun _ => 0) = 0 := by simp [mix]
          rw [← hz]
          exact mix_mono E h (fun U hU => (ih r U hU (by omega)).1)
        · intro hr
          rw [gstep]
          exact mix_mono E h (fun U hU => (ih r U hU (by omega)).2 (by omega))
  intro r E h k hk
  obtain ⟨a,b⟩ := all k r E h hk
  refine ⟨sub_nonneg.mp a,?_⟩
  intro h'
  have l := b h'
  unfold G at l
  linarith
