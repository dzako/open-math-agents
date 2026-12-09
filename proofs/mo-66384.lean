import OMAStatements.S_mo_66384

namespace OMA.S_mo_66384

open Finset

section Basics
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

/-- closed neighbourhood of `w` without `v` -/
def cl (v w : Fin n) : Finset (Fin n) := insert w ((G.neighborFinset w).erase v)

lemma card_cl_le (v w : Fin n) (h : G.Adj v w) : (cl G v w).card ≤ G.degree w := by
  unfold cl
  have h1 : v ∈ G.neighborFinset w := by simpa using h.symm
  have := Finset.card_insert_le w ((G.neighborFinset w).erase v)
  rw [Finset.card_erase_of_mem h1, SimpleGraph.card_neighborFinset_eq_degree] at this
  have hd : 1 ≤ G.degree w := by
    rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_pos.mpr ⟨v, h1⟩
  omega

lemma cover_sub (hd : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) (v : Fin n) :
    Finset.univ.erase v ⊆ (G.neighborFinset v).biUnion (cl G v) := by
  intro x hx
  rw [Finset.mem_erase] at hx
  rw [Finset.mem_biUnion]
  rcases hd v x with h | h | ⟨w, h1, h2⟩
  · exact absurd h.symm hx.1
  · exact ⟨x, by simpa using h, by simp [cl]⟩
  · exact ⟨w, by simpa using h1, by simp [cl, hx.1, h2]⟩

lemma cover (hd : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) (v : Fin n) :
    n - 1 ≤ ∑ w ∈ G.neighborFinset v, G.degree w := by
  have h1 := Finset.card_le_card (cover_sub G hd v)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at h1
  refine h1.trans (Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w hw => ?_))
  exact card_cl_le G v w (by simpa using hw)

lemma cover_strict (hd : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) (v w1 w2 x : Fin n)
    (h1 : G.Adj v w1) (h2 : G.Adj v w2) (h12 : w1 ≠ w2) (hx1 : x ∈ cl G v w1) (hx2 : x ∈ cl G v w2) :
    n ≤ ∑ w ∈ G.neighborFinset v, G.degree w := by
  have hsub := Finset.card_le_card (cover_sub G hd v)
  rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin] at hsub
  have hw1 : w1 ∈ G.neighborFinset v := by simpa using h1
  rw [← Finset.insert_erase hw1, Finset.biUnion_insert] at hsub
  rw [← Finset.insert_erase hw1, Finset.sum_insert (by simp)]
  have hU := Finset.card_union_add_card_inter (cl G v w1) (((G.neighborFinset v).erase w1).biUnion (cl G v))
  have hI : 1 ≤ (cl G v w1 ∩ ((G.neighborFinset v).erase w1).biUnion (cl G v)).card := by
    apply Finset.card_pos.mpr
    refine ⟨x, Finset.mem_inter.mpr ⟨hx1, Finset.mem_biUnion.mpr ⟨w2, ?_, hx2⟩⟩⟩
    simp [h12.symm, h2]
  have hB : (((G.neighborFinset v).erase w1).biUnion (cl G v)).card ≤
      ∑ w ∈ (G.neighborFinset v).erase w1, G.degree w :=
    Finset.card_biUnion_le.trans (Finset.sum_le_sum fun w hw => card_cl_le G v w (by
      have := (Finset.mem_erase.mp hw).2; simpa using this))
  have := card_cl_le G v w1 h1
  have hn : 1 ≤ n := Fin.pos v
  omega

lemma tight_indep (hd : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) (v w1 w2 : Fin n)
    (ht : ∑ w ∈ G.neighborFinset v, G.degree w < n)
    (h1 : G.Adj v w1) (h2 : G.Adj v w2) : ¬ G.Adj w1 w2 := by
  intro h
  have h12 : w1 ≠ w2 := G.ne_of_adj h
  have := cover_strict G hd v w1 w2 w2 h1 h2 h12
    (by simp [cl, h, G.ne_of_adj h2 |>.symm]) (by simp [cl])
  omega

lemma tight_common (hd : ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v) (v w1 w2 x : Fin n)
    (ht : ∑ w ∈ G.neighborFinset v, G.degree w < n)
    (h1 : G.Adj v w1) (h2 : G.Adj v w2) (h12 : w1 ≠ w2) (hx1 : G.Adj w1 x) (hx2 : G.Adj w2 x) :
    x = v := by
  by_contra hxv
  have := cover_strict G hd v w1 w2 x h1 h2 h12
    (by simp [cl, hx1, hxv]) (by simp [cl, hx2, hxv])
  omega

/-- double counting over ordered adjacent pairs -/
lemma dc (F : Fin n → Fin n → ℕ) :
    ∑ v, ∑ w ∈ G.neighborFinset v, F v w = ∑ w, ∑ v ∈ G.neighborFinset w, F v w := by
  simp_rw [SimpleGraph.neighborFinset_eq_filter, Finset.sum_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun v _ => ?_
  simp [G.adj_comm]

end Basics


section LB
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

def D2 : Prop := ∀ u v, u=v ∨ G.Adj u v ∨ ∃ w, G.Adj u w ∧ G.Adj w v

lemma nbr_sum_le (hdeg : ∀ v, G.degree v ≤ 4) (v : Fin n) :
    ∑ w ∈ G.neighborFinset v, G.degree w ≤ 4 * G.degree v := by
  have := Finset.sum_le_card_nsmul (G.neighborFinset v) (fun w => G.degree w) 4 (fun w _ => hdeg w)
  rw [SimpleGraph.card_neighborFinset_eq_degree] at this
  simpa [mul_comm] using this

lemma mindeg (hdeg : ∀ v, G.degree v ≤ 4) (hd : D2 G) (v : Fin n) : n - 1 ≤ 4 * G.degree v :=
  (cover G hd v).trans (nbr_sum_le G hdeg v)

lemma sq_sum (hd : D2 G) : n * (n - 1) ≤ ∑ v, G.degree v * G.degree v := by
  have h1 : ∑ _v : Fin n, (n - 1) ≤ ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w :=
    Finset.sum_le_sum fun v _ => cover G hd v
  rw [dc G (fun _ w => G.degree w)] at h1
  simp only [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_univ, Fintype.card_fin] at h1
  exact h1

/-- the fan lemma -/
lemma fan (hd : D2 G) (b : Fin n) (T B : Finset (Fin n)) (hT : T ⊆ G.neighborFinset b)
    (htight : ∀ u ∈ T, ∑ w ∈ G.neighborFinset u, G.degree w < n)
    (hNB : ∀ u ∈ T, G.neighborFinset u ⊆ B) (hb : b ∈ B) :
    ∑ u ∈ T, (G.degree u - 1) + ((G.neighborFinset b).filter (· ∈ B)).card + 1 ≤ B.card := by
  set U := T.biUnion (fun u => (G.neighborFinset u).erase b) with hU
  have hUc : U.card = ∑ u ∈ T, (G.degree u - 1) := by
    rw [hU, Finset.card_biUnion]
    · refine Finset.sum_congr rfl fun u hu => ?_
      have : b ∈ G.neighborFinset u := by
        have := hT hu; rw [SimpleGraph.mem_neighborFinset] at this ⊢; exact this.symm
      rw [Finset.card_erase_of_mem this, SimpleGraph.card_neighborFinset_eq_degree]
    · intro u hu u' hu' huu'
      rw [Function.onFun, Finset.disjoint_left]
      intro x hx hx'
      simp only [Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx hx'
      have hbu : G.Adj u b := by
        have := hT hu; rw [SimpleGraph.mem_neighborFinset] at this; exact this.symm
      have hbu' : G.Adj b u' := by
        have := hT hu'; rw [SimpleGraph.mem_neighborFinset] at this; exact this
      exact huu' (tight_common G hd u b x u' (htight u hu) hbu hx.2 (Ne.symm hx.1) hbu' (hx'.2.symm)).symm
  have hsub : insert b (U ∪ (G.neighborFinset b).filter (· ∈ B)) ⊆ B := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter, hU, Finset.mem_biUnion,
      Finset.mem_erase] at hx
    rcases hx with rfl | ⟨u, hu, _, hx⟩ | ⟨_, hx⟩
    · exact hb
    · exact hNB u hu hx
    · exact hx
  have hdisj : Disjoint U ((G.neighborFinset b).filter (· ∈ B)) := by
    rw [Finset.disjoint_left]
    intro x hx hx'
    simp only [hU, Finset.mem_biUnion, Finset.mem_erase, SimpleGraph.mem_neighborFinset] at hx
    simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hx'
    obtain ⟨u, hu, hxb, hux⟩ := hx
    have hbu : G.Adj u b := by
      have := hT hu; rw [SimpleGraph.mem_neighborFinset] at this; exact this.symm
    exact tight_indep G hd u b x (htight u hu) hbu hux hx'.1
  have hbn : b ∉ U ∪ (G.neighborFinset b).filter (· ∈ B) := by
    simp [hU]
  have := Finset.card_le_card hsub
  rw [Finset.card_insert_of_notMem hbn, Finset.card_union_of_disjoint hdisj, hUc] at this
  exact this

end LB

section LB2
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma sq_sum' (k : ℕ) (hk : ∀ v, k ≤ ∑ w ∈ G.neighborFinset v, G.degree w) :
    n * k ≤ ∑ v, G.degree v * G.degree v := by
  have h1 : ∑ _v : Fin n, k ≤ ∑ v, ∑ w ∈ G.neighborFinset v, G.degree w :=
    Finset.sum_le_sum fun v _ => hk v
  rw [dc G (fun _ w => G.degree w)] at h1
  simp only [Finset.sum_const, smul_eq_mul, SimpleGraph.card_neighborFinset_eq_degree,
    Finset.card_univ, Fintype.card_fin] at h1
  exact h1

lemma ecount (P Q : Fin n → Prop) [DecidablePred P] [DecidablePred Q] :
    ∑ v ∈ Finset.univ.filter P, ((G.neighborFinset v).filter Q).card =
    ∑ w ∈ Finset.univ.filter Q, ((G.neighborFinset w).filter P).card := by
  have := dc G (fun v w => if P v ∧ Q w then 1 else 0)
  rw [Finset.sum_filter, Finset.sum_filter]
  simp_rw [Finset.card_filter]
  convert this using 2 with v _ w _
  · split_ifs with h <;> simp [h]
  · split_ifs with h <;> simp [h, and_comm]

lemma sum_le_of_mem (hdeg : ∀ v, G.degree v ≤ 4) (s : Finset (Fin n)) (w : Fin n) (hw : w ∈ s) :
    ∑ x ∈ s, G.degree x + 4 ≤ 4 * s.card + G.degree w := by
  rw [← Finset.add_sum_erase s _ hw]
  have hs := Finset.sum_le_card_nsmul (s.erase w) (fun w => G.degree w) 4 (fun w _ => hdeg w)
  have hc := Finset.card_erase_add_one hw
  simp only [smul_eq_mul] at hs
  omega

lemma sum34 (h34 : ∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 4) (s : Finset (Fin n)) :
    ∑ x ∈ s, G.degree x = 3 * s.card + (s.filter (fun x => ¬ G.degree x = 3)).card := by
  rw [Finset.card_filter, Finset.card_eq_sum_ones, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x _ => ?_
  have := h34 x
  split_ifs with h <;> omega

lemma lb_min (k : ℕ) (hk : ∀ v, k ≤ G.degree v) : n * k ≤ ∑ v, G.degree v := by
  have := Finset.card_nsmul_le_sum Finset.univ (fun v => G.degree v) k (fun v _ => hk v)
  simpa using this

lemma deg_even : Even (∑ v, G.degree v) := by
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges]; exact even_two_mul _

lemma lb10 (hn : n = 10) (hdeg : ∀ v, G.degree v ≤ 4) (hd : D2 G) : 30 ≤ ∑ v, G.degree v := by
  have := lb_min G 3 fun v => by have := mindeg G hdeg hd v; omega
  subst hn; omega

lemma lb14 (hn : n = 14) (hdeg : ∀ v, G.degree v ≤ 4) (hd : D2 G) : 56 ≤ ∑ v, G.degree v := by
  have := lb_min G 4 fun v => by have := mindeg G hdeg hd v; omega
  subst hn; omega

lemma lb15 (hn : n = 15) (hdeg : ∀ v, G.degree v ≤ 4) (hd : D2 G) : 60 ≤ ∑ v, G.degree v := by
  have := lb_min G 4 fun v => by have := mindeg G hdeg hd v; omega
  subst hn; omega

lemma sq_bound (hdeg : ∀ v, G.degree v ≤ 4) (h2 : ∀ v, 2 ≤ G.degree v) :
    ∑ v, G.degree v * G.degree v + 8 * n + (Finset.univ.filter (fun v => G.degree v = 3)).card
      ≤ 6 * ∑ v, G.degree v := by
  have : ∀ v, G.degree v * G.degree v + 8 + (if G.degree v = 3 then 1 else 0) ≤ 6 * G.degree v := by
    intro v
    have h1 := hdeg v; have h2 := h2 v
    interval_cases (G.degree v) <;> simp
  have := Finset.sum_le_sum (s := Finset.univ) fun v _ => this v
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_boole] at this
  simpa [Finset.card_univ, mul_comm] using this

lemma lb67 (hn : n = 6 ∨ n = 7) (hdeg : ∀ v, G.degree v ≤ 4) (hd : D2 G) :
    2 * n + 2 ≤ ∑ v, G.degree v := by
  have h2 : ∀ v, 2 ≤ G.degree v := fun v => by have := mindeg G hdeg hd v; omega
  have := sq_bound G hdeg h2
  have h3 := sq_sum' G (n - 1) (cover G hd)
  have he := deg_even G
  obtain ⟨r, hr⟩ := he
  rcases hn with rfl | rfl <;> omega

lemma lb7 (hn : n = 7) (hdeg : ∀ v, G.degree v ≤ 4) (hd : D2 G) :
    18 ≤ ∑ v, G.degree v := by
  have h2 : ∀ v, 2 ≤ G.degree v := fun v => by have := mindeg G hdeg hd v; omega
  have := sq_bound G hdeg h2
  have h3 := sq_sum' G (n - 1) (cover G hd)
  have he := deg_even G
  obtain ⟨r, hr⟩ := he
  subst hn; omega

lemma lb8 (hn : n = 8) (hdeg : ∀ v, G.degree v ≤ 4) (hd : D2 G) : 22 ≤ ∑ v, G.degree v := by
  subst hn
  have h2 : ∀ v, 2 ≤ G.degree v := fun v => by have := mindeg G hdeg hd v; omega
  have hb := sq_bound G hdeg h2
  have he := deg_even G
  obtain ⟨r, hr⟩ := he
  by_cases h3 : ∃ v, G.degree v = 3
  · obtain ⟨v, hv⟩ := h3
    have : 1 ≤ (Finset.univ.filter (fun v => G.degree v = 3)).card :=
      Finset.card_pos.mpr ⟨v, by simp [hv]⟩
    have h3 := sq_sum' G 7 (cover G hd)
    omega
  · push Not at h3
    have hk : ∀ v, 8 ≤ ∑ w ∈ G.neighborFinset v, G.degree w := by
      intro v
      have hc := cover G hd v
      have hev : Even (∑ w ∈ G.neighborFinset v, G.degree w) := by
        apply Finset.even_sum
        intro w _
        have := hdeg w; have := h2 w; have := h3 w
        interval_cases (G.degree w) <;> first | decide | (exfalso; omega)
      obtain ⟨t, ht⟩ := hev
      omega
    have := sq_sum' G 8 hk
    omega

end LB2

section LB3
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma setup34 (h34 : ∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 4) :
    ∑ v, G.degree v + (Finset.univ.filter (fun v => G.degree v = 3)).card = 4 * n ∧
    (Finset.univ.filter (fun v => G.degree v = 3)).card +
      (Finset.univ.filter (fun v => ¬ G.degree v = 3)).card = n := by
  have h1 := sum34 G h34 Finset.univ
  have h2 := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin n)))
    (fun v => G.degree v = 3)
  simp only [Finset.card_univ, Fintype.card_fin] at h1 h2
  constructor <;> omega

lemma nsum34 (h34 : ∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 4) (u : Fin n) :
    ∑ w ∈ G.neighborFinset u, G.degree w =
      3 * G.degree u + ((G.neighborFinset u).filter (fun x => ¬ G.degree x = 3)).card := by
  rw [sum34 G h34, SimpleGraph.card_neighborFinset_eq_degree]

lemma kle (u : Fin n) (p : Fin n → Prop) [DecidablePred p] :
    ((G.neighborFinset u).filter p).card ≤ G.degree u := by
  rw [← SimpleGraph.card_neighborFinset_eq_degree]; exact Finset.card_filter_le _ _

lemma lb11 (hn : n = 11) (hdeg : ∀ v, G.degree v ≤ 4) (hd : D2 G) : 36 ≤ ∑ v, G.degree v := by
  subst hn
  by_contra hlt
  have h34 : ∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 4 :=
    fun v => ⟨by have := mindeg G hdeg hd v; omega, hdeg v⟩
  obtain ⟨hs, hc⟩ := setup34 G h34
  obtain ⟨r, hr⟩ := deg_even G
  have hk : ∀ u ∈ Finset.univ.filter (fun v => G.degree v = 3),
      1 ≤ ((G.neighborFinset u).filter (fun x => ¬ G.degree x = 3)).card := by
    intro u hu
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have := cover G hd u; rw [nsum34 G h34, hu] at this; omega
  have he := ecount G (fun v => G.degree v = 3) (fun v => ¬ G.degree v = 3)
  have hL := Finset.card_nsmul_le_sum _ _ 1 hk
  have hR := Finset.sum_le_card_nsmul (Finset.univ.filter (fun v => ¬ G.degree v = 3))
    (fun w => ((G.neighborFinset w).filter (fun x => G.degree x = 3)).card) 4
    (fun w _ => (kle G w _).trans (hdeg w))
  simp only [smul_eq_mul] at hL hR
  omega

lemma lb12 (hn : n = 12) (hdeg : ∀ v, G.degree v ≤ 4) (hd : D2 G) : 42 ≤ ∑ v, G.degree v := by
  subst hn
  by_contra hlt
  have h34 : ∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 4 :=
    fun v => ⟨by have := mindeg G hdeg hd v; omega, hdeg v⟩
  obtain ⟨hs, hc⟩ := setup34 G h34
  obtain ⟨r, hr⟩ := deg_even G
  set A := Finset.univ.filter (fun v => G.degree v = 3) with hA
  set B := Finset.univ.filter (fun v => ¬ G.degree v = 3) with hB
  set k : Fin 12 → ℕ := fun u => ((G.neighborFinset u).filter (fun x => ¬ G.degree x = 3)).card
    with hkdef
  have hk : ∀ u ∈ A, 2 ≤ k u := by
    intro u hu
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have := cover G hd u; rw [nsum34 G h34, hu] at this; simp only [hkdef]; omega
  have he : ∑ u ∈ A, k u = ∑ w ∈ B, ((G.neighborFinset w).filter (fun x => G.degree x = 3)).card :=
    ecount G (fun v => G.degree v = 3) (fun v => ¬ G.degree v = 3)
  have hR := Finset.sum_le_card_nsmul B
    (fun w => ((G.neighborFinset w).filter (fun x => G.degree x = 3)).card) 4
    (fun w _ => (kle G w _).trans (hdeg w))
  set A2 := A.filter (fun u => k u ≤ 2) with hA2
  have hsplit : ∑ u ∈ A2, k u + ∑ u ∈ A.filter (fun u => ¬ k u ≤ 2), k u = ∑ u ∈ A, k u :=
    Finset.sum_filter_add_sum_filter_not A (fun u => k u ≤ 2) k
  have hc2 : A2.card + (A.filter (fun u => ¬ k u ≤ 2)).card = A.card :=
    Finset.card_filter_add_card_filter_not (s := A) (fun u => k u ≤ 2)
  have hL1 : A2.card • 2 ≤ ∑ u ∈ A2, k u :=
    Finset.card_nsmul_le_sum A2 k 2 (fun u hu => hk u (Finset.mem_filter.mp hu).1)
  have hL2 : (A.filter (fun u => ¬ k u ≤ 2)).card • 3 ≤ ∑ u ∈ A.filter (fun u => ¬ k u ≤ 2), k u :=
    Finset.card_nsmul_le_sum (A.filter (fun u => ¬ k u ≤ 2)) k 3
    (fun u hu => by have := (Finset.mem_filter.mp hu).2; omega)
  simp only [smul_eq_mul] at hR hL1 hL2
  -- injection
  have hinj : A2.card ≤ (B.powersetCard 2).card := by
    apply Finset.card_le_card_of_injOn (fun u => (G.neighborFinset u).filter (fun x => ¬ G.degree x = 3))
    · intro u hu
      have hu' := Finset.mem_filter.mp hu
      have h2 := hk u hu'.1
      simp only [Finset.mem_coe, Finset.mem_powersetCard]
      refine ⟨fun x hx => by simp [hB, (Finset.mem_filter.mp hx).2], ?_⟩
      simp only [hkdef] at h2 hu'; omega
    · intro u hu u' hu' heq
      simp only [Finset.mem_coe] at hu hu'
      have hu1 := Finset.mem_filter.mp hu
      have hu2 := Finset.mem_filter.mp hu1.1
      simp only [Finset.mem_univ, true_and] at hu2
      have hku : k u = 2 := by have := hk u hu1.1; omega
      obtain ⟨h1, h2, hne, hF⟩ := Finset.card_eq_two.mp hku
      simp only at hF heq
      have m1 : h1 ∈ (G.neighborFinset u).filter (fun x => ¬ G.degree x = 3) := by rw [hF]; simp
      have m2 : h2 ∈ (G.neighborFinset u).filter (fun x => ¬ G.degree x = 3) := by rw [hF]; simp
      have m1' := m1; have m2' := m2
      rw [heq] at m1' m2'
      simp only [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at m1 m2 m1' m2'
      have ht : ∑ w ∈ G.neighborFinset u, G.degree w < 12 := by
        rw [nsum34 G h34, hu2]; simp only [hkdef] at hku; omega
      exact (tight_common G hd u h1 h2 u' ht m1.1 m2.1 hne m1'.1.symm m2'.1.symm).symm
  rw [Finset.card_powersetCard] at hinj
  have hB4 : B.card ≤ 4 := by omega
  have := Nat.choose_le_choose 2 hB4
  have h42 : Nat.choose 4 2 = 6 := by decide
  omega

lemma lb13 (hn : n = 13) (hdeg : ∀ v, G.degree v ≤ 4) (hd : D2 G) : 48 ≤ ∑ v, G.degree v := by
  subst hn
  by_contra hlt
  have h34 : ∀ v, 3 ≤ G.degree v ∧ G.degree v ≤ 4 :=
    fun v => ⟨by have := mindeg G hdeg hd v; omega, hdeg v⟩
  obtain ⟨hs, hc⟩ := setup34 G h34
  obtain ⟨r, hr⟩ := deg_even G
  set A := Finset.univ.filter (fun v => G.degree v = 3) with hA
  set B := Finset.univ.filter (fun v => ¬ G.degree v = 3) with hB
  have hk : ∀ u ∈ A, ((G.neighborFinset u).filter (fun x => ¬ G.degree x = 3)).card = 3 ∧
      ∑ w ∈ G.neighborFinset u, G.degree w < 13 := by
    intro u hu
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hu
    have := cover G hd u; rw [nsum34 G h34, hu] at this ⊢
    have := kle G u (fun x => ¬ G.degree x = 3); rw [hu] at this
    omega
  have hNB : ∀ u ∈ A, G.neighborFinset u ⊆ B := by
    intro u hu x hx
    have h1 := (hk u hu).1
    have hu' := hu
    simp only [hA, Finset.mem_filter, Finset.mem_univ, true_and] at hu'
    have h1' : ((G.neighborFinset u).filter (fun x => ¬ G.degree x = 3)).card =
        (G.neighborFinset u).card := by rw [h1, SimpleGraph.card_neighborFinset_eq_degree, hu']
    rw [Finset.card_filter_eq_iff] at h1'
    simpa [hB] using h1' x hx
  have he : ∑ u ∈ A, ((G.neighborFinset u).filter (fun x => ¬ G.degree x = 3)).card =
      ∑ w ∈ B, ((G.neighborFinset w).filter (fun x => G.degree x = 3)).card :=
    ecount G (fun v => G.degree v = 3) (fun v => ¬ G.degree v = 3)
  have hL : ∑ u ∈ A, ((G.neighborFinset u).filter (fun x => ¬ G.degree x = 3)).card = 3 * A.card := by
    rw [Finset.sum_congr rfl fun u hu => (hk u hu).1]; simp [mul_comm]
  obtain ⟨b, hbB, hb3⟩ : ∃ b ∈ B, 3 ≤ ((G.neighborFinset b).filter (fun x => G.degree x = 3)).card := by
    by_contra hno
    push Not at hno
    have := Finset.sum_le_card_nsmul B
      (fun w => ((G.neighborFinset w).filter (fun x => G.degree x = 3)).card) 2
      (fun w hw => by have := hno w hw; omega)
    simp only [smul_eq_mul] at this
    omega
  set T := (G.neighborFinset b).filter (fun x => G.degree x = 3) with hT
  have hfan := fan G hd b T B (Finset.filter_subset _ _)
    (fun u hu => (hk u (by simp [hA, (Finset.mem_filter.mp hu).2])).2)
    (fun u hu => hNB u (by simp [hA, (Finset.mem_filter.mp hu).2])) hbB
  have hT2 : ∑ u ∈ T, (G.degree u - 1) = 2 * T.card := by
    rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]]; simp [mul_comm]
  have hfB : (G.neighborFinset b).filter (· ∈ B) = (G.neighborFinset b).filter (fun x => ¬ G.degree x = 3) := by
    ext x; simp [hB]
  have hpart := Finset.card_filter_add_card_filter_not (s := G.neighborFinset b) (fun x => G.degree x = 3)
  rw [SimpleGraph.card_neighborFinset_eq_degree, ← hT] at hpart
  have hdb : G.degree b = 4 := by
    have := h34 b; have := (Finset.mem_filter.mp hbB).2; omega
  rw [hT2, hfB] at hfan
  omega

end LB3

section LB4
variable {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]

lemma part3 (h24 : ∀ v, 2 ≤ G.degree v ∧ G.degree v ≤ 4) (s : Finset (Fin n)) :
    s.card = (s.filter (fun x => G.degree x = 2)).card + (s.filter (fun x => G.degree x = 3)).card +
      (s.filter (fun x => G.degree x = 4)).card ∧
    ∑ x ∈ s, G.degree x = 2 * (s.filter (fun x => G.degree x = 2)).card +
      3 * (s.filter (fun x => G.degree x = 3)).card + 4 * (s.filter (fun x => G.degree x = 4)).card := by
  constructor
  · rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.card_eq_sum_ones,
      ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := h24 x
    split_ifs <;> omega
  · rw [Finset.card_filter, Finset.card_filter, Finset.card_filter, Finset.mul_sum, Finset.mul_sum,
      Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun x _ => ?_
    have := h24 x
    split_ifs <;> omega

lemma lb9 (hn : n = 9) (hdeg : ∀ v, G.degree v ≤ 4) (hd : D2 G) : 28 ≤ ∑ v, G.degree v := by
  subst hn
  by_contra hlt
  have h24 : ∀ v, 2 ≤ G.degree v ∧ G.degree v ≤ 4 :=
    fun v => ⟨by have := mindeg G hdeg hd v; omega, hdeg v⟩
  obtain ⟨r, hr⟩ := deg_even G
  obtain ⟨hc, hs⟩ := part3 G h24 Finset.univ
  simp only [Finset.card_univ, Fintype.card_fin] at hc
  have he : ∑ u ∈ Finset.univ.filter (fun v => G.degree v = 2),
        ((G.neighborFinset u).filter (fun x => G.degree x = 4)).card =
      ∑ w ∈ Finset.univ.filter (fun v => G.degree v = 4),
        ((G.neighborFinset w).filter (fun x => G.degree x = 2)).card :=
    ecount G (fun v => G.degree v = 2) (fun v => G.degree v = 4)
  set S := Finset.univ.filter (fun v => G.degree v = 2) with hS
  set C := Finset.univ.filter (fun v => G.degree v = 3) with hC
  set H := Finset.univ.filter (fun v => G.degree v = 4) with hH
  have hSH : ∀ u ∈ S, G.neighborFinset u ⊆ H := by
    intro u hu x hx
    have hu' := (Finset.mem_filter.mp hu).2
    have h1 := sum_le_of_mem G hdeg _ x hx
    have h2 := cover G hd u
    rw [SimpleGraph.card_neighborFinset_eq_degree, hu'] at h1
    have := hdeg x
    simp only [hH, Finset.mem_filter, Finset.mem_univ, true_and]
    omega
  have hSt : ∀ u ∈ S, ∑ w ∈ G.neighborFinset u, G.degree w < 9 := by
    intro u hu
    have := nbr_sum_le G hdeg u
    rw [(Finset.mem_filter.mp hu).2] at this; omega
  have hL : ∑ u ∈ S, ((G.neighborFinset u).filter (fun x => G.degree x = 4)).card = 2 * S.card := by
    have h2 : ∀ u ∈ S, ((G.neighborFinset u).filter (fun x => G.degree x = 4)).card = 2 := by
      intro u hu
      rw [Finset.filter_true_of_mem (fun x hx => by
        simpa [hH] using hSH u hu hx), SimpleGraph.card_neighborFinset_eq_degree,
        (Finset.mem_filter.mp hu).2]
    rw [Finset.sum_congr rfl h2]; simp [mul_comm]
  have hfanH : ∀ h ∈ H, ((G.neighborFinset h).filter (fun x => G.degree x = 2)).card + 1 ≤
      H.card ∧ 5 ≤ H.card + C.card := by
    intro h hh
    have hf := fan G hd h ((G.neighborFinset h).filter (fun x => G.degree x = 2)) H
      (Finset.filter_subset _ _) (fun u hu => hSt u (by simp [hS, (Finset.mem_filter.mp hu).2]))
      (fun u hu => hSH u (by simp [hS, (Finset.mem_filter.mp hu).2])) hh
    have hT : ∑ u ∈ (G.neighborFinset h).filter (fun x => G.degree x = 2), (G.degree u - 1) =
        ((G.neighborFinset h).filter (fun x => G.degree x = 2)).card := by
      rw [Finset.sum_congr rfl fun u hu => by rw [(Finset.mem_filter.mp hu).2]]; simp
    have hfH : (G.neighborFinset h).filter (· ∈ H) = (G.neighborFinset h).filter (fun x => G.degree x = 4) := by
      ext x; simp [hH]
    rw [hT, hfH] at hf
    obtain ⟨hp, _⟩ := part3 G h24 (G.neighborFinset h)
    rw [SimpleGraph.card_neighborFinset_eq_degree, (Finset.mem_filter.mp hh).2] at hp
    have : ((G.neighborFinset h).filter (fun x => G.degree x = 3)).card ≤ C.card := by
      apply Finset.card_le_card
      intro x hx; simp [hC, (Finset.mem_filter.mp hx).2]
    have e1 : ((G.neighborFinset h).filter (fun x => G.degree x = 2)).card +
      ((G.neighborFinset h).filter (fun x => G.degree x = 4)).card + 1 ≤ H.card := hf
    have e2 : 4 = ((G.neighborFinset h).filter (fun x => G.degree x = 2)).card +
      ((G.neighborFinset h).filter (fun x => G.degree x = 3)).card +
      ((G.neighborFinset h).filter (fun x => G.degree x = 4)).card := hp
    constructor <;> omega
  rcases Finset.eq_empty_or_nonempty H with hHe | ⟨h0, hh0⟩
  · rw [hHe] at he
    simp only [Finset.sum_empty] at he
    rw [hHe] at hc hs
    simp at hc hs
    omega
  · have h0' := hfanH h0 hh0
    have hR := Finset.sum_le_card_nsmul H
      (fun w => ((G.neighborFinset w).filter (fun x => G.degree x = 2)).card) (H.card - 1)
      (fun w hw => by have := (hfanH w hw).1; omega)
    simp only [smul_eq_mul] at hR
    have hHc : H.card ≤ 9 := by omega
    have h0'' := h0'.2
    interval_cases hh : H.card <;> omega

end LB4

section Comp

def A (n c i j : ℕ) : Prop :=
  i ≠ j ∧ ((i < j ∧ c / 2 ^ (i * n + j) % 2 = 1) ∨ (j < i ∧ c / 2 ^ (j * n + i) % 2 = 1))

instance (n c i j : ℕ) : Decidable (A n c i j) := by unfold A; infer_instance

def degN (n c i : ℕ) : ℕ := (List.range n).foldl (fun s j => s + if A n c i j then 1 else 0) 0

def score (n c : ℕ) : ℕ := (List.range n).foldl (fun s i => s + degN n c i) 0

def ok (n D c : ℕ) : Prop :=
  (∀ i < n, degN n c i ≤ D) ∧
  (∀ i < n, ∀ j < n, i = j ∨ A n c i j ∨ ∃ w < n, A n c i w ∧ A n c w j) ∧
  (∃ i < n, ∃ j < n, i ≠ j ∧ ¬ A n c i j)

instance (n D c : ℕ) : Decidable (ok n D c) := by unfold ok; infer_instance

def stepF (n D s c : ℕ) : ℕ :=
  if ok n D c ∧ (s = 0 ∨ score n c < score n (s - 1)) then c + 1 else s

def finder (n D : ℕ) : ℕ := (List.range (2 ^ (n * n))).foldl (fun s c => stepF n D s c) 0

lemma primrec_pow : Primrec₂ ((· ^ ·) : ℕ → ℕ → ℕ) := Primrec₂.unpaired'.1 Nat.Primrec.pow

lemma fa_lt {β : Type} [Primcodable β] {R : ℕ → β → Prop} (hR : PrimrecRel R) {f : β → ℕ}
    (hf : Primrec f) : PrimrecPred (fun y => ∀ x < f y, R x y) := by
  have h0 := PrimrecRel.forall_mem_list hR
  have h := h0.comp (Primrec.list_range.comp hf) Primrec.id
  exact h.of_eq (by simp)

lemma ex_lt {β : Type} [Primcodable β] {R : ℕ → β → Prop} (hR : PrimrecRel R) {f : β → ℕ}
    (hf : Primrec f) : PrimrecPred (fun y => ∃ x < f y, R x y) := by
  have h0 := PrimrecRel.exists_mem_list hR
  have h := h0.comp (Primrec.list_range.comp hf) Primrec.id
  exact h.of_eq (by simp)

-- x = (n, c, i, j)
lemma primrec_A : PrimrecPred (fun x : ℕ × ℕ × ℕ × ℕ => A x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  have hn : Primrec (fun x : ℕ × ℕ × ℕ × ℕ => x.1) := Primrec.fst
  have hc : Primrec (fun x : ℕ × ℕ × ℕ × ℕ => x.2.1) := Primrec.fst.comp Primrec.snd
  have hi : Primrec (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.1) := Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
  have hj : Primrec (fun x : ℕ × ℕ × ℕ × ℕ => x.2.2.2) := Primrec.snd.comp (Primrec.snd.comp Primrec.snd)
  have hb : ∀ {f g : ℕ × ℕ × ℕ × ℕ → ℕ}, Primrec f → Primrec g →
      PrimrecPred (fun x => x.2.1 / 2 ^ (f x * x.1 + g x) % 2 = 1) := by
    intro f g hf hg
    refine Primrec.eq.comp ?_ (Primrec.const (1:ℕ))
    refine Primrec.nat_mod.comp ?_ (Primrec.const 2)
    refine Primrec.nat_div.comp hc ?_
    exact primrec_pow.comp (Primrec.const 2) (Primrec.nat_add.comp (Primrec.nat_mul.comp hf hn) hg)
  unfold A
  refine PrimrecPred.and (Primrec.eq.comp hi hj).not (PrimrecPred.or ?_ ?_)
  · exact (Primrec.nat_lt.comp hi hj).and (hb hi hj)
  · exact (Primrec.nat_lt.comp hj hi).and (hb hj hi)

lemma primrec_A' {α : Type*} [Primcodable α] {fn fc fi fj : α → ℕ} (hn : Primrec fn) (hc : Primrec fc)
    (hi : Primrec fi) (hj : Primrec fj) : PrimrecPred (fun a => A (fn a) (fc a) (fi a) (fj a)) :=
  primrec_A.comp (Primrec.pair hn (Primrec.pair hc (Primrec.pair hi hj)))

lemma primrec_degN : Primrec (fun x : ℕ × ℕ × ℕ => degN x.1 x.2.1 x.2.2) := by
  unfold degN
  refine Primrec.list_foldl (f := fun x : ℕ × ℕ × ℕ => List.range x.1) (g := fun _ => (0:ℕ))
    (h := fun x p => p.1 + if A x.1 x.2.1 x.2.2 p.2 then 1 else 0)
    (Primrec.list_range.comp Primrec.fst) (Primrec.const (0:ℕ)) ?_
  refine Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) ?_
  refine Primrec.ite ?_ (Primrec.const (1:ℕ)) (Primrec.const (0:ℕ))
  exact primrec_A' (Primrec.fst.comp Primrec.fst) (Primrec.fst.comp (Primrec.snd.comp Primrec.fst))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.fst)) (Primrec.snd.comp Primrec.snd)

lemma primrec_score : Primrec₂ score := by
  unfold score
  refine Primrec.list_foldl (f := fun x : ℕ × ℕ => List.range x.1) (g := fun _ => (0:ℕ))
    (h := fun x p => p.1 + degN x.1 x.2 p.2)
    (Primrec.list_range.comp Primrec.fst) (Primrec.const (0:ℕ)) ?_
  refine Primrec.nat_add.comp (Primrec.fst.comp Primrec.snd) ?_
  exact primrec_degN.comp (Primrec.pair (Primrec.fst.comp Primrec.fst)
    (Primrec.pair (Primrec.snd.comp Primrec.fst) (Primrec.snd.comp Primrec.snd)))

-- y = (n, D, c)
lemma primrec_ok : PrimrecPred (fun y : ℕ × ℕ × ℕ => ok y.1 y.2.1 y.2.2) := by
  have hn : Primrec (fun y : ℕ × ℕ × ℕ => y.1) := Primrec.fst
  have hD : Primrec (fun y : ℕ × ℕ × ℕ => y.2.1) := Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun y : ℕ × ℕ × ℕ => y.2.2) := Primrec.snd.comp Primrec.snd
  unfold ok
  refine PrimrecPred.and ?_ (PrimrecPred.and ?_ ?_)
  · have R : PrimrecRel (fun (i : ℕ) (y : ℕ × ℕ × ℕ) => degN y.1 y.2.2 i ≤ y.2.1) :=
      Primrec.nat_le.comp (primrec_degN.comp (Primrec.pair (hn.comp Primrec.snd)
        (Primrec.pair (hc.comp Primrec.snd) Primrec.fst))) (hD.comp Primrec.snd)
    have h := fa_lt R hn
    exact h
  · -- innermost: w, (j, i, y)
    have R4 : PrimrecRel (fun (w : ℕ) (z : ℕ × ℕ × ℕ × ℕ × ℕ) =>
        A z.2.2.1 z.2.2.2.2 z.2.1 w ∧ A z.2.2.1 z.2.2.2.2 w z.1) := by
      have zn : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      have zc : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd)))
      have zi : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
      have zj : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) :=
        Primrec.fst.comp Primrec.snd
      exact PrimrecPred.and (primrec_A' zn zc zi Primrec.fst) (primrec_A' zn zc Primrec.fst zj)
    have R3 : PrimrecRel (fun (j : ℕ) (z : ℕ × ℕ × ℕ × ℕ) =>
        z.1 = j ∨ A z.2.1 z.2.2.2 z.1 j ∨ ∃ w < z.2.1, A z.2.1 z.2.2.2 z.1 w ∧ A z.2.1 z.2.2.2 w j) := by
      have zn : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
      have zc : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      have zi : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
      refine PrimrecPred.or (Primrec.eq.comp zi Primrec.fst)
        (PrimrecPred.or (primrec_A' zn zc zi Primrec.fst) ?_)
      have h := ex_lt R4 zn
      exact h
    have R2 : PrimrecRel (fun (i : ℕ) (y : ℕ × ℕ × ℕ) =>
        ∀ j < y.1, i = j ∨ A y.1 y.2.2 i j ∨ ∃ w < y.1, A y.1 y.2.2 i w ∧ A y.1 y.2.2 w j) :=
      by have h := fa_lt R3 (hn.comp Primrec.snd); exact h
    have h := fa_lt R2 hn
    exact h
  · have R3 : PrimrecRel (fun (j : ℕ) (z : ℕ × ℕ × ℕ × ℕ) => z.1 ≠ j ∧ ¬ A z.2.1 z.2.2.2 z.1 j) := by
      have zn : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.1) :=
        Primrec.fst.comp (Primrec.snd.comp Primrec.snd)
      have zc : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.2.2.2) :=
        Primrec.snd.comp (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))
      have zi : Primrec (fun p : ℕ × ℕ × ℕ × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
      exact PrimrecPred.and (Primrec.eq.comp zi Primrec.fst).not (primrec_A' zn zc zi Primrec.fst).not
    have R2 : PrimrecRel (fun (i : ℕ) (y : ℕ × ℕ × ℕ) => ∃ j < y.1, i ≠ j ∧ ¬ A y.1 y.2.2 i j) :=
      by have h := ex_lt R3 (hn.comp Primrec.snd); exact h
    have h := ex_lt R2 hn
    exact h

lemma primrec_finder : Primrec₂ finder := by
  unfold finder
  refine Primrec.list_foldl (f := fun x : ℕ × ℕ => List.range (2 ^ (x.1 * x.1))) (g := fun _ => (0:ℕ))
    (h := fun x p => stepF x.1 x.2 p.1 p.2) (Primrec.list_range.comp
    (primrec_pow.comp (Primrec.const 2) (Primrec.nat_mul.comp Primrec.fst Primrec.fst)))
    (Primrec.const (0:ℕ)) ?_
  unfold stepF
  have hn : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ => p.1.1) := Primrec.fst.comp Primrec.fst
  have hD : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ => p.1.2) := Primrec.snd.comp Primrec.fst
  have hs : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ => p.2.1) := Primrec.fst.comp Primrec.snd
  have hc : Primrec (fun p : (ℕ × ℕ) × ℕ × ℕ => p.2.2) := Primrec.snd.comp Primrec.snd
  refine Primrec.ite ?_ (Primrec.succ.comp hc) hs
  refine PrimrecPred.and (primrec_ok.comp (Primrec.pair hn (Primrec.pair hD hc))) ?_
  refine PrimrecPred.or (Primrec.eq.comp hs (Primrec.const (0:ℕ))) ?_
  exact Primrec.nat_lt.comp (primrec_score.comp hn hc)
    (primrec_score.comp hn (Primrec.nat_sub.comp hs (Primrec.const (1:ℕ))))

end Comp


section Bridge

lemma foldl_add_eq (f : ℕ → ℕ) (m : ℕ) :
    (List.range m).foldl (fun s j => s + f j) 0 = ∑ j ∈ Finset.range m, f j := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.range_succ, List.foldl_append, ih, Finset.sum_range_succ]; simp

lemma adj_iff (n c : ℕ) (u v : Fin n) : (graphOfCode n c).Adj u v ↔ A n c u v := by
  unfold graphOfCode A
  rw [SimpleGraph.fromRel_adj]
  simp only [Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, Fin.lt_def, ne_eq, Fin.ext_iff]

lemma degree_eq (n c : ℕ) (u : Fin n) [DecidableRel (graphOfCode n c).Adj] :
    (graphOfCode n c).degree u = degN n c u := by
  unfold degN
  rw [foldl_add_eq (fun j => if A n c u j then 1 else 0), Finset.sum_range (fun j => if A n c u j then 1 else 0)]
  rw [← SimpleGraph.card_neighborFinset_eq_degree, SimpleGraph.neighborFinset_eq_filter, Finset.card_filter]
  simp [adj_iff]

lemma ncard_nb {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (v : Fin n) :
    (G.neighborSet v).ncard = G.degree v := by
  rw [← SimpleGraph.card_neighborSet_eq_degree, ← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]

lemma edges_eq {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] :
    ∑ v, G.degree v = 2 * G.edgeSet.ncard := by
  rw [SimpleGraph.sum_degrees_eq_twice_card_edges, ← SimpleGraph.coe_edgeFinset, Set.ncard_coe_finset]

lemma score_eq (n c : ℕ) : score n c = 2 * (graphOfCode n c).edgeSet.ncard := by
  classical
  rw [← edges_eq]
  unfold score
  rw [foldl_add_eq (degN n c), Finset.sum_range (degN n c)]
  simp [degree_eq]

lemma ok_iff (n D c : ℕ) : ok n D c ↔ qualifies D (graphOfCode n c) := by
  classical
  unfold ok qualifies
  simp only [ncard_nb, degree_eq, adj_iff]
  constructor
  · rintro ⟨h1, h2, i, hi, j, hj, h3, h4⟩
    refine ⟨fun v => h1 v v.2, fun u v => ?_, ⟨i, hi⟩, ⟨j, hj⟩, by simpa [Fin.ext_iff] using h3, h4⟩
    rcases h2 u u.2 v v.2 with h | h | ⟨w, hw, h⟩
    · left; exact Fin.ext h
    · right; left; exact h
    · right; right; exact ⟨⟨w, hw⟩, h⟩
  · rintro ⟨h1, h2, ⟨i, j, h3, h4⟩⟩
    refine ⟨fun i hi => h1 ⟨i, hi⟩, fun i hi j hj => ?_, i, i.2, j, j.2,
      by simpa [Fin.ext_iff] using h3, h4⟩
    rcases h2 ⟨i, hi⟩ ⟨j, hj⟩ with h | h | ⟨w, h⟩
    · left; simpa using congrArg Fin.val h
    · right; left; exact h
    · right; right; exact ⟨w, w.2, h⟩

lemma bits_exist (p : ℕ → Bool) : ∀ m, ∃ c < 2 ^ m, ∀ k < m, c.testBit k = p k
  | 0 => ⟨0, by simp, fun k hk => absurd hk (Nat.not_lt_zero _)⟩
  | m+1 => by
    obtain ⟨c, hc, h⟩ := bits_exist p m
    cases hp : p m
    · refine ⟨c, by rw [pow_succ]; omega, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · exact h k hk
      · rw [hp]; exact Nat.testBit_lt_two_pow hc
    · refine ⟨2 ^ m + c, by rw [pow_succ]; omega, fun k hk => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk | rfl
      · rw [Nat.testBit_two_pow_add_gt hk]; exact h k hk
      · rw [hp, Nat.testBit_two_pow_add_eq, Nat.testBit_lt_two_pow hc]; rfl

lemma exists_code (n : ℕ) (G : SimpleGraph (Fin n)) : ∃ c < 2 ^ (n * n), graphOfCode n c = G := by
  classical
  obtain ⟨c, hc, h⟩ := bits_exist (fun k => if h : k / n < n ∧ k % n < n then
    decide (G.Adj ⟨k / n, h.1⟩ ⟨k % n, h.2⟩) else false) (n * n)
  refine ⟨c, hc, ?_⟩
  have key : ∀ u v : Fin n, c.testBit (u.val * n + v.val) = decide (G.Adj u v) := by
    intro u v
    have hu := u.2
    have hv := v.2
    have hlt : u.val * n + v.val < n * n := by nlinarith
    have h1 : (u.val * n + v.val) / n = u.val := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega : 0 < n), Nat.div_eq_of_lt v.2, zero_add]
    have h2 : (u.val * n + v.val) % n = v.val := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt v.2]
    rw [h _ hlt]
    simp [h1, h2]
  ext u v
  unfold graphOfCode
  rw [SimpleGraph.fromRel_adj, key, key]
  simp only [decide_eq_true_eq]
  constructor
  · rintro ⟨_, ⟨_, h⟩ | ⟨_, h⟩⟩
    · exact h
    · exact h.symm
  · intro h
    refine ⟨G.ne_of_adj h, ?_⟩
    rcases lt_trichotomy u v with l | e | g
    · exact Or.inl ⟨l, h⟩
    · exact absurd e (G.ne_of_adj h)
    · exact Or.inr ⟨g, h.symm⟩

def fold (n D m : ℕ) : ℕ := (List.range m).foldl (fun s c => stepF n D s c) 0

lemma fold_spec (n D : ℕ) : ∀ m, (fold n D m = 0 ↔ ∀ c < m, ¬ ok n D c) ∧
    ∀ c, fold n D m = c + 1 → c < m ∧ ok n D c ∧ ∀ c' < m, ok n D c' → score n c ≤ score n c'
  | 0 => by simp [fold]
  | m+1 => by
    obtain ⟨ih1, ih2⟩ := fold_spec n D m
    have hf : fold n D (m+1) = stepF n D (fold n D m) m := by
      simp [fold, List.range_succ, List.foldl_append]
    rw [hf]
    by_cases hcond : ok n D m ∧ (fold n D m = 0 ∨ score n m < score n (fold n D m - 1))
    · rw [stepF, if_pos hcond]
      obtain ⟨hok, hor⟩ := hcond
      refine ⟨⟨fun h => absurd h (by omega), fun h => absurd hok (h m (by omega))⟩, ?_⟩
      intro c hc
      have hcm : c = m := by omega
      subst hcm
      refine ⟨by omega, hok, fun c' hc' hok' => ?_⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | rfl
      · rcases hor with h0 | hlt
        · exact absurd hok' (ih1.1 h0 c' hc')
        · obtain ⟨d, hd⟩ : ∃ d, fold n D c = d + 1 := ⟨fold n D c - 1, by
            rcases Nat.eq_zero_or_pos (fold n D c) with h | h
            · exact absurd hok' (ih1.1 h c' hc')
            · omega⟩
          have := (ih2 d hd).2.2 c' hc' hok'
          rw [hd, Nat.add_sub_cancel] at hlt
          omega
      · exact le_rfl
    · rw [stepF, if_neg hcond]
      refine ⟨⟨fun h c hc => ?_, fun h => ih1.2 (fun c hc => h c (by omega))⟩, ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.1 hc with hc | rfl
        · exact ih1.1 h c hc
        · exact fun hok => hcond ⟨hok, Or.inl h⟩
      · intro c hc
        obtain ⟨h1, h2, h3⟩ := ih2 c hc
        refine ⟨by omega, h2, fun c' hc' hok' => ?_⟩
        rcases Nat.lt_succ_iff_lt_or_eq.1 hc' with hc' | rfl
        · exact h3 c' hc' hok'
        · rw [hc, Nat.add_sub_cancel] at hcond
          push Not at hcond
          exact (hcond hok').2

lemma finder_eq (n D : ℕ) : finder n D = fold n D (2 ^ (n * n)) := rfl

lemma finder_zero (n D : ℕ) : finder n D = 0 ↔ ¬∃ G : SimpleGraph (Fin n), qualifies D G := by
  rw [finder_eq, (fold_spec n D _).1]
  constructor
  · rintro h ⟨G, hG⟩
    obtain ⟨c, hc, rfl⟩ := exists_code n G
    exact h c hc ((ok_iff _ _ _).2 hG)
  · intro h c _ hok
    exact h ⟨_, (ok_iff _ _ _).1 hok⟩

lemma finder_some (n D code : ℕ) (h : finder n D = code + 1) :
    qualifies D (graphOfCode n code) ∧ ∀ G : SimpleGraph (Fin n), qualifies D G →
      (graphOfCode n code).edgeSet.ncard ≤ G.edgeSet.ncard := by
  rw [finder_eq] at h
  obtain ⟨_, hok, hmin⟩ := (fold_spec n D _).2 code h
  refine ⟨(ok_iff _ _ _).1 hok, fun G hG => ?_⟩
  obtain ⟨c', hc', rfl⟩ := exists_code n G
  have := hmin c' hc' ((ok_iff _ _ _).2 hG)
  rw [score_eq, score_eq] at this
  omega

lemma lb_small {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0 < n) (hd : D2 G) :
    2 * (n - 1) ≤ ∑ v, G.degree v := by
  have hc : G.Connected := by
    have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
    refine ⟨fun u v => ?_⟩
    rcases hd u v with rfl | h | ⟨w, h1, h2⟩
    · exact SimpleGraph.Reachable.refl _
    · exact h.reachable
    · exact h1.reachable.trans h2.reachable
  have := hc.card_vert_le_card_edgeSet_add_one
  rw [edges_eq]
  rw [Nat.card_eq_fintype_card, Fintype.card_fin, Nat.card_coe_set_eq] at this
  omega

lemma table_entry (n t w : ℕ) (hw : ok n 4 w) (hsw : score n w = 2 * t)
    (hlb : ∀ (G : SimpleGraph (Fin n)) [DecidableRel G.Adj], (∀ v, G.degree v ≤ 4) → D2 G → 2 * t ≤ ∑ v, G.degree v) :
    ∃ code, finder n 4 = code + 1 ∧ (graphOfCode n code).edgeSet.ncard = t := by
  classical
  have hq := (ok_iff _ _ _).1 hw
  have hne : finder n 4 ≠ 0 := fun h => (finder_zero n 4).1 h ⟨_, hq⟩
  obtain ⟨code, hcode⟩ := Nat.exists_eq_succ_of_ne_zero hne
  refine ⟨code, hcode, ?_⟩
  obtain ⟨hq', hmin⟩ := finder_some n 4 code hcode
  have h1 := hmin _ hq
  rw [score_eq] at hsw
  obtain ⟨hdeg, hd, _⟩ := hq'
  have h2 := hlb (graphOfCode n code) (fun v => by rw [← ncard_nb]; exact hdeg v) hd
  rw [edges_eq] at h2
  omega

end Bridge

end OMA.S_mo_66384

open OMA.S_mo_66384 in
theorem OMA.solution : type_of% @OMA.S_mo_66384.main := by
  classical
  refine ⟨finder, primrec_finder.to_comp, fun n D => ⟨finder_zero n D, finder_some n D⟩, ?_⟩
  intro ⟨k, hk⟩
  interval_cases k
  · show ∃ code, finder 3 4 = code + 1 ∧ (graphOfCode 3 code).edgeSet.ncard = 2
    exact table_entry 3 2 36 (by decide +kernel) (by decide +kernel)
      (fun G _ hdeg hd => by have := lb_small G (by norm_num) hd; omega)
  · show ∃ code, finder 4 4 = code + 1 ∧ (graphOfCode 4 code).edgeSet.ncard = 3
    exact table_entry 4 3 2184 (by decide +kernel) (by decide +kernel)
      (fun G _ hdeg hd => by have := lb_small G (by norm_num) hd; omega)
  · show ∃ code, finder 5 4 = code + 1 ∧ (graphOfCode 5 code).edgeSet.ncard = 4
    exact table_entry 5 4 30 (by decide +kernel) (by decide +kernel)
      (fun G _ hdeg hd => by have := lb_small G (by norm_num) hd; omega)
  · show ∃ code, finder 6 4 = code + 1 ∧ (graphOfCode 6 code).edgeSet.ncard = 7
    exact table_entry 6 7 8586800 (by decide +kernel) (by decide +kernel)
      (fun G _ hdeg hd => by have := lb67 G (Or.inl rfl) hdeg hd; omega)
  · show ∃ code, finder 7 4 = code + 1 ∧ (graphOfCode 7 code).edgeSet.ncard = 9
    exact table_entry 7 9 2199192207922 (by decide +kernel) (by decide +kernel)
      (fun G _ hdeg hd => by have := lb7 G rfl hdeg hd; omega)
  · show ∃ code, finder 8 4 = code + 1 ∧ (graphOfCode 8 code).edgeSet.ncard = 11
    exact table_entry 8 11 963692727432 (by decide +kernel) (by decide +kernel)
      (fun G _ hdeg hd => by have := lb8 G rfl hdeg hd; omega)
  · show ∃ code, finder 9 4 = code + 1 ∧ (graphOfCode 9 code).edgeSet.ncard = 14
    exact table_entry 9 14 6917535646236035370 (by decide +kernel) (by decide +kernel)
      (fun G _ hdeg hd => by have := lb9 G rfl hdeg hd; omega)
  · show ∃ code, finder 10 4 = code + 1 ∧ (graphOfCode 10 code).edgeSet.ncard = 15
    exact table_entry 10 15 147862852019593322824 (by decide +kernel) (by decide +kernel)
      (fun G _ hdeg hd => by have := lb10 G rfl hdeg hd; omega)
  · show ∃ code, finder 11 4 = code + 1 ∧ (graphOfCode 11 code).edgeSet.ncard = 18
    exact table_entry 11 18 158533790735235714671064499344 (by decide +kernel) (by decide +kernel)
      (fun G _ hdeg hd => by have := lb11 G rfl hdeg hd; omega)
  · show ∃ code, finder 12 4 = code + 1 ∧ (graphOfCode 12 code).edgeSet.ncard = 21
    exact table_entry 12 21 332550387861474190890288615637944864 (by decide +kernel) (by decide +kernel)
      (fun G _ hdeg hd => by have := lb12 G rfl hdeg hd; omega)
  · show ∃ code, finder 13 4 = code + 1 ∧ (graphOfCode 13 code).edgeSet.ncard = 24
    exact table_entry 13 24 5575696723189376142586825602909121343422644 (by decide +kernel) (by decide +kernel)
      (fun G _ hdeg hd => by have := lb13 G rfl hdeg hd; omega)
  · show ∃ code, finder 14 4 = code + 1 ∧ (graphOfCode 14 code).edgeSet.ncard = 28
    exact table_entry 14 28 93538960329958482317158090156591772497468741394584 (by decide +kernel) (by decide +kernel)
      (fun G _ hdeg hd => by have := lb14 G rfl hdeg hd; omega)
  · show ∃ code, finder 15 4 = code + 1 ∧ (graphOfCode 15 code).edgeSet.ncard = 30
    exact table_entry 15 30 957812636267463331847534983639286049213390722150705424 (by decide +kernel) (by decide +kernel)
      (fun G _ hdeg hd => by have := lb15 G rfl hdeg hd; omega)
