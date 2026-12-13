import OMAReductions.R_arxiv_2012_15502_R3
import Mathlib
open Finset
open scoped ENat

private def sepBound {n : ℕ} (H : SimpleGraph (Fin n)) (M : ℕ) : Prop :=
  ∀ U S T : Finset (Fin n), (∀ x, x ∈ U ∨ x ∈ S ∨ x ∈ T) →
    (∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬ H.Adj x y) →
    min S.card T.card ≤ M * U.card

theorem OMA.solution : OMA.R_arxiv_2012_15502_R3.H3 := by
  classical
  intro n M t H hs ht
  change sepBound H M at hs
  let ball (x : Fin n) (i : ℕ) := univ.filter fun y => H.edist x y ≤ i
  have mem (x y : Fin n) (i : ℕ) : y ∈ ball x i ↔ H.edist x y ≤ i := by
    simp [ball]
  have big (x : Fin n) : n < 2 * (ball x t).card := by
    have grow (i : ℕ) (h : 2 * (ball x i).card ≤ n) :
        (1 + 1 / ((M : ℝ)+1)) ^ i ≤ ((ball x i).card : ℝ) := by
      induction i with
      | zero =>
        rw [pow_zero]
        exact_mod_cast (show 1 ≤ (ball x 0).card from
          card_pos.mpr ⟨x, (mem x x 0).mpr (by simp)⟩)
      | succ i ih =>
        let S := ball x i
        let V := ball x (i+1)
        have sub : S ⊆ V := by
          intro y hy
          exact (mem x y _).mpr (((mem x y _).mp hy).trans (by simp))
        have c := card_le_card sub
        change 2 * V.card ≤ n at h
        have lo := ih (by change 2 * S.card ≤ n; omega)
        have sep := hs (V \ S) S Vᶜ (by
          intro y
          by_cases hyv : y ∈ V
          · by_cases hys : y ∈ S
            · exact .inr (.inl hys)
            · exact .inl (mem_sdiff.mpr ⟨hyv,hys⟩)
          · exact .inr (.inr (mem_compl.mpr hyv))) (by
          intro y hy z hz
          have out := mem_compl.mp hz
          refine ⟨fun e => out (e ▸ sub hy),fun a => out ?_⟩
          apply (mem x z _).mpr
          have a1 := SimpleGraph.edist_eq_one_iff_adj.mpr a
          rw [Nat.cast_add,Nat.cast_one]
          exact (SimpleGraph.edist_triangle (G := H) (v := y)).trans
            (add_le_add ((mem x y i).mp hy) a1.le))
        have side : S.card ≤ Vᶜ.card := by
          rw [card_compl,Fintype.card_fin]
          omega
        rw [min_eq_left side] at sep
        have add : S.card + (V \ S).card = V.card := by rw [card_sdiff_of_subset sub]; omega
        have alg : (S.card : ℝ) ≤ ((M : ℝ)+1) * ((V \ S).card : ℝ) := by
          exact_mod_cast sep.trans (Nat.mul_le_mul_right _ (Nat.le_succ M))
        have addR : (S.card : ℝ) + ((V \ S).card : ℝ) = V.card := by exact_mod_cast add
        rw [pow_succ]
        refine (mul_le_mul_of_nonneg_right lo (by positivity)).trans ?_
        change (S.card : ℝ) * _ ≤ (V.card : ℝ)
        rw [← addR,mul_add,mul_one,mul_one_div,add_le_add_iff_left]
        exact (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact alg)
    by_contra! h
    have upper : ((ball x t).card : ℝ) ≤ n := by exact_mod_cast (show (ball x t).card ≤ n by omega)
    exact ht.not_ge ((grow t h).trans upper)
  have he : H.ediam ≤ ((2*t : ℕ) : ℕ∞) := by
    apply SimpleGraph.ediam_le_of_edist_le
    intro x y
    have h : (ball x t ∩ ball y t).Nonempty := by
      apply card_pos.mp
      have hx := big x
      have hy := big y
      have hu := card_le_univ (ball x t ∪ ball y t)
      rw [Fintype.card_fin] at hu
      have := card_union_add_card_inter (ball x t) (ball y t)
      omega
    obtain ⟨z,hz⟩ := h
    obtain ⟨h1,h2⟩ := mem_inter.mp hz
    have b := (mem y z t).mp h2
    rw [SimpleGraph.edist_comm] at b
    rw [two_mul,Nat.cast_add]
    exact (SimpleGraph.edist_triangle (G := H) (v := z)).trans (add_le_add ((mem x z t).mp h1) b)
  simpa [SimpleGraph.diam] using ENat.toNat_le_toNat he (ENat.coe_ne_top (2*t))
