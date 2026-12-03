import OMAReductions.R_wp_1_factorization_conjecture_R1_H2_R1
import Mathlib.Combinatorics.Hall.Finite

/-!
# Proof of `wp-1-factorization-conjecture.R1.H2.R1.H1`

We prove König's 1-factorization theorem for finite regular bipartite simple graphs:
every `k`-regular `2`-colorable graph `G` has a proper `k`-edge-coloring
(`Nonempty (G.lineGraph.Coloring (Fin k))`).

1. **`regular_bipartite_matching`:** Given any `(r + 1)`-regular graph `H` respecting a bipartition
   `part : V → Bool`, double counting directed edges across the bipartition `(L, R)` yields both
   `Fintype.card L = Fintype.card R` and Hall's marriage condition `S.card ≤ (S.biUnion N).card`.
   Hall's marriage theorem produces a bijection `e : L ≃ R` along edges of `H`, which induces a
   fixed-point-free involution `mate : V → V` with `H.Adj x (mate x)` for every `x`.
2. **`konig_regular_bipartite`:** By induction on `r`, deleting the perfect matching given by
   `mate` leaves an `r`-regular bipartite subgraph `H'`. Coloring `H'` with `Fin r` by the
   induction hypothesis and assigning `Fin.last r` to the deleted matching edges yields a proper
   `(r + 1)`-coloring of `H.lineGraph`.
-/

namespace KonigBipartiteHelper

private theorem regular_bipartite_matching
    {V : Type*} [Fintype V] [DecidableEq V]
    (part : V → Bool) (r : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj]
    (hpart : ∀ u v : V, H.Adj u v → part u ≠ part v)
    (hreg : H.IsRegularOfDegree (r + 1)) :
    ∃ mate : V → V,
      (∀ x : V, H.Adj x (mate x)) ∧
      (∀ x : V, mate (mate x) = x) := by
  let L := {u : V // part u = true}
  let R := {v : V // part v = false}
  let N : L → Finset R := fun u => Finset.univ.filter (fun v => H.Adj u.1 v.1)
  let M : R → Finset L := fun v => Finset.univ.filter (fun u => H.Adj u.1 v.1)
  have hN_card : ∀ u : L, (N u).card = r + 1 := by
    intro u
    have hbij : (N u).card = (H.neighborFinset u.1).card := by
      refine Finset.card_bij (fun v _ => v.1) ?_ ?_ ?_
      · intro v hv
        exact (H.mem_neighborFinset u.1 v.1).mpr (Finset.mem_filter.mp hv).2
      · intro v₁ _ v₂ _ heq
        exact Subtype.ext heq
      · intro w hw
        have hadj : H.Adj u.1 w := (H.mem_neighborFinset u.1 w).mp hw
        have hne : part u.1 ≠ part w := hpart u.1 w hadj
        have hpw : part w = false := by
          rw [u.2] at hne
          cases h : part w
          · rfl
          · exact False.elim (hne h.symm)
        exact ⟨⟨w, hpw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩, rfl⟩
    rw [hbij, SimpleGraph.card_neighborFinset_eq_degree, hreg u.1]
  have hM_card : ∀ v : R, (M v).card = r + 1 := by
    intro v
    have hbij : (M v).card = (H.neighborFinset v.1).card := by
      refine Finset.card_bij (fun u _ => u.1) ?_ ?_ ?_
      · intro u hu
        exact (H.mem_neighborFinset v.1 u.1).mpr ((Finset.mem_filter.mp hu).2).symm
      · intro u₁ _ u₂ _ heq
        exact Subtype.ext heq
      · intro w hw
        have hadj : H.Adj v.1 w := (H.mem_neighborFinset v.1 w).mp hw
        have hne : part v.1 ≠ part w := hpart v.1 w hadj
        have hpw : part w = true := by
          rw [v.2] at hne
          cases h : part w
          · exact False.elim (hne h.symm)
          · rfl
        exact ⟨⟨w, hpw⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj.symm⟩, rfl⟩
    rw [hbij, SimpleGraph.card_neighborFinset_eq_degree, hreg v.1]
  let ind : L → R → ℕ := fun u v => if H.Adj u.1 v.1 then 1 else 0
  have hind_R : ∀ u : L, ∑ v : R, ind u v = r + 1 := by
    intro u
    have hc : ∑ v : R, ind u v = (N u).card := by simp [ind, N]
    rw [hc, hN_card u]
  have hind_L : ∀ v : R, ∑ u : L, ind u v = r + 1 := by
    intro v
    have hc : ∑ u : L, ind u v = (M v).card := by simp [ind, M]
    rw [hc, hM_card v]
  have hcard_eq : Fintype.card L = Fintype.card R := by
    have h1 : ∑ u : L, ∑ v : R, ind u v = Fintype.card L * (r + 1) := by
      simp [hind_R]
    have h2 : ∑ v : R, ∑ u : L, ind u v = Fintype.card R * (r + 1) := by
      simp [hind_L]
    have hm : Fintype.card L * (r + 1) = Fintype.card R * (r + 1) := by
      rw [← h1, ← h2, Finset.sum_comm]
    exact Nat.eq_of_mul_eq_mul_right (Nat.succ_pos r) hm
  have hHall : ∀ S : Finset L, S.card ≤ (S.biUnion N).card := by
    intro S
    let T := S.biUnion N
    have hlow : ∑ u ∈ S, ∑ v ∈ T, ind u v = S.card * (r + 1) := by
      have hrow : ∀ u ∈ S, ∑ v ∈ T, ind u v = r + 1 := by
        intro u hu
        have hfilt : T.filter (fun v => H.Adj u.1 v.1) = N u := by
          ext v
          simp only [Finset.mem_filter, N, Finset.mem_univ, true_and]
          refine ⟨fun h => h.2, fun hadj => ⟨?_, hadj⟩⟩
          exact Finset.mem_biUnion.mpr ⟨u, hu, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hadj⟩⟩
        have hc : ∑ v ∈ T, ind u v = (T.filter (fun v => H.Adj u.1 v.1)).card := by
          simp [ind]
        rw [hc, hfilt, hN_card u]
      rw [Finset.sum_congr rfl hrow, Finset.sum_const, smul_eq_mul]
    have hhigh : ∑ v ∈ T, ∑ u ∈ S, ind u v ≤ T.card * (r + 1) := by
      have hcol : ∀ v ∈ T, ∑ u ∈ S, ind u v ≤ r + 1 := by
        intro v _
        calc
          ∑ u ∈ S, ind u v ≤ ∑ u : L, ind u v :=
            Finset.sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
          _ = r + 1 := hind_L v
      calc
        ∑ v ∈ T, ∑ u ∈ S, ind u v ≤ ∑ _v ∈ T, (r + 1) := Finset.sum_le_sum hcol
        _ = T.card * (r + 1) := by rw [Finset.sum_const, smul_eq_mul]
    have hmul : S.card * (r + 1) ≤ T.card * (r + 1) := by
      rw [← hlow, Finset.sum_comm]
      exact hhigh
    exact Nat.le_of_mul_le_mul_right hmul (Nat.succ_pos r)
  obtain ⟨f, hf_inj, hf_mem⟩ := (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hHall
  have hf_bij : Function.Bijective f :=
    (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard_eq⟩
  let e : L ≃ R := Equiv.ofBijective f hf_bij
  have he_adj : ∀ u : L, H.Adj u.1 (e u).1 := by
    intro u
    exact (Finset.mem_filter.mp (hf_mem u)).2
  let mate : V → V := fun x =>
    if hx : part x = true then
      (e ⟨x, hx⟩).1
    else
      (e.symm ⟨x, Bool.eq_false_iff.mpr hx⟩).1
  refine ⟨mate, ?_, ?_⟩
  · intro x
    by_cases hx : part x = true
    · change H.Adj x (if h : part x = true then (e ⟨x, h⟩).1 else _)
      rw [dif_pos hx]
      exact he_adj ⟨x, hx⟩
    · change H.Adj x (if h : part x = true then _ else (e.symm ⟨x, Bool.eq_false_iff.mpr h⟩).1)
      rw [dif_neg hx]
      let r_x : R := ⟨x, Bool.eq_false_iff.mpr hx⟩
      have hadj := he_adj (e.symm r_x)
      have heq : (e (e.symm r_x)).1 = x := by simp [r_x]
      rw [heq] at hadj
      exact hadj.symm
  · intro x
    by_cases hx : part x = true
    · have hmx : mate x = (e ⟨x, hx⟩).1 := dif_pos hx
      have hpmx : ¬ part (mate x) = true := by
        rw [hmx, (e ⟨x, hx⟩).2]
        decide
      change (if h : part (mate x) = true then (e ⟨mate x, h⟩).1
        else (e.symm ⟨mate x, Bool.eq_false_iff.mpr h⟩).1) = x
      rw [dif_neg hpmx]
      have hsub : (⟨mate x, Bool.eq_false_iff.mpr hpmx⟩ : R) = e ⟨x, hx⟩ :=
        Subtype.ext hmx
      rw [hsub, Equiv.symm_apply_apply]
    · let r_x : R := ⟨x, Bool.eq_false_iff.mpr hx⟩
      have hmx : mate x = (e.symm r_x).1 := dif_neg hx
      have hpmx : part (mate x) = true := by
        rw [hmx]
        exact (e.symm r_x).2
      change (if h : part (mate x) = true then (e ⟨mate x, h⟩).1
        else (e.symm ⟨mate x, Bool.eq_false_iff.mpr h⟩).1) = x
      rw [dif_pos hpmx]
      have hsub : (⟨mate x, hpmx⟩ : L) = e.symm r_x :=
        Subtype.ext hmx
      rw [hsub, Equiv.apply_symm_apply]

private theorem konig_regular_bipartite
    {V : Type*} [Fintype V] [DecidableEq V]
    (part : V → Bool) :
    ∀ (r : ℕ) (H : SimpleGraph V) [DecidableRel H.Adj],
      (∀ u v : V, H.Adj u v → part u ≠ part v) →
      H.IsRegularOfDegree r →
      Nonempty (H.lineGraph.Coloring (Fin r))
  | 0, H, _, _, hreg => by
      have hempty : ∀ e : H.edgeSet, False := by
        rintro ⟨e, he⟩
        induction e using Sym2.ind with
        | _ u v =>
          have hadj : H.Adj u v := H.mem_edgeSet.mp he
          have hmem : v ∈ H.neighborFinset u := (H.mem_neighborFinset u v).mpr hadj
          have hpos : 0 < (H.neighborFinset u).card := Finset.card_pos.mpr ⟨v, hmem⟩
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u] at hpos
          exact Nat.lt_irrefl 0 hpos
      exact ⟨SimpleGraph.Coloring.mk (fun e => False.elim (hempty e))
        (fun {e} _ _ => False.elim (hempty e))⟩
  | r + 1, H, _, hpart, hreg => by
      classical
      obtain ⟨mate, hmate_adj, hmate_invol⟩ := regular_bipartite_matching part r H hpart hreg
      let H' : SimpleGraph V :=
        { Adj := fun x y => H.Adj x y ∧ y ≠ mate x
          symm := ⟨fun x y h => ⟨h.1.symm, fun heq => h.2 (by rw [heq, hmate_invol])⟩⟩
          loopless := ⟨fun x h => H.ne_of_adj h.1 rfl⟩ }
      have hpart' : ∀ u v : V, H'.Adj u v → part u ≠ part v :=
        fun u v h => hpart u v h.1
      have hreg' : H'.IsRegularOfDegree r := by
        intro x
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        have hnf : H'.neighborFinset x = (H.neighborFinset x).erase (mate x) := by
          ext y
          simp only [SimpleGraph.mem_neighborFinset, Finset.mem_erase, H', and_comm]
        have hmem_mate : mate x ∈ H.neighborFinset x :=
          (H.mem_neighborFinset x (mate x)).mpr (hmate_adj x)
        have hcardH : (H.neighborFinset x).card = r + 1 := by
          rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x]
        rw [hnf, Finset.card_erase_of_mem hmem_mate, hcardH]
        omega
      obtain ⟨c'⟩ := konig_regular_bipartite part r H' hpart' hreg'
      let col : H.edgeSet → Fin (r + 1) := fun e =>
        if he : e.1 ∈ H'.edgeSet then (c' ⟨e.1, he⟩).castSucc else Fin.last r
      refine ⟨SimpleGraph.Coloring.mk col ?_⟩
      intro e₁ e₂ hadj_lg hcol_eq
      rw [SimpleGraph.lineGraph_adj_iff_exists] at hadj_lg
      obtain ⟨hne_e, w, hw1, hw2⟩ := hadj_lg
      obtain ⟨x, hx_eq⟩ := Sym2.mem_iff_exists.mp hw1
      obtain ⟨y, hy_eq⟩ := Sym2.mem_iff_exists.mp hw2
      have hwx : H.Adj w x := by
        have hm := e₁.2
        rw [hx_eq] at hm
        exact H.mem_edgeSet.mp hm
      have hwy : H.Adj w y := by
        have hm := e₂.2
        rw [hy_eq] at hm
        exact H.mem_edgeSet.mp hm
      have hxy_ne : x ≠ y := by
        intro hxy
        subst hxy
        exact hne_e (Subtype.ext (by rw [hx_eq, hy_eq]))
      by_cases he1 : e₁.1 ∈ H'.edgeSet <;> by_cases he2 : e₂.1 ∈ H'.edgeSet
      · simp only [col, he1, he2, ↓reduceDIte] at hcol_eq
        have hc_eq : c' ⟨e₁.1, he1⟩ = c' ⟨e₂.1, he2⟩ := Fin.castSucc_inj.mp hcol_eq
        have hadj' : H'.lineGraph.Adj ⟨e₁.1, he1⟩ ⟨e₂.1, he2⟩ := by
          rw [SimpleGraph.lineGraph_adj_iff_exists]
          refine ⟨?_, w, hw1, hw2⟩
          intro heq
          injection heq with hv
          exact hne_e (Subtype.ext hv)
        exact c'.valid hadj' hc_eq
      · simp only [col, he1, he2, ↓reduceDIte] at hcol_eq
        exact Fin.castSucc_ne_last _ hcol_eq
      · simp only [col, he1, he2, ↓reduceDIte] at hcol_eq
        exact Fin.castSucc_ne_last _ hcol_eq.symm
      · have hx_mate : x = mate w := by
          by_contra hne_x
          have hmem' : e₁.1 ∈ H'.edgeSet := by
            rw [hx_eq]
            exact H'.mem_edgeSet.mpr ⟨hwx, hne_x⟩
          exact he1 hmem'
        have hy_mate : y = mate w := by
          by_contra hne_y
          have hmem' : e₂.1 ∈ H'.edgeSet := by
            rw [hy_eq]
            exact H'.mem_edgeSet.mpr ⟨hwy, hne_y⟩
          exact he2 hmem'
        exact hxy_ne (hx_mate.trans hy_mate.symm)

end KonigBipartiteHelper

theorem OMA.solution : OMA.R_wp_1_factorization_conjecture_R1_H2_R1.H1 := by
  intro n k _ _ _ _ _ G _ hreg _ hcol2
  obtain ⟨col⟩ := hcol2
  let part : Fin (2 * n) → Bool := fun v => decide (col v = 0)
  have hpart : ∀ u v : Fin (2 * n), G.Adj u v → part u ≠ part v := by
    intro u v hadj heq
    have hvalid : col u ≠ col v := col.valid hadj
    have hiff : (col u = 0) ↔ (col v = 0) := by
      simpa [part] using heq
    by_cases hcu : col u = 0
    · have hcv : col v = 0 := hiff.mp hcu
      exact hvalid (hcu.trans hcv.symm)
    · have hcv : col v ≠ 0 := fun h => hcu (hiff.mpr h)
      have hu1 : (col u).1 ≠ 0 := fun h => hcu (Fin.ext h)
      have hv1 : (col v).1 ≠ 0 := fun h => hcv (Fin.ext h)
      have hu_lt : (col u).1 < 2 := (col u).2
      have hv_lt : (col v).1 < 2 := (col v).2
      exact hvalid (Fin.ext (by omega))
  exact KonigBipartiteHelper.konig_regular_bipartite part k G hpart hreg
