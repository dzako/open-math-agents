import OMAReductions.R_arxiv_2012_15502_R3
import Mathlib
open Finset

private def sepBound {n : ℕ} (H : SimpleGraph (Fin n)) (M : ℕ) : Prop :=
  ∀ U S T : Finset (Fin n), (∀ x, x ∈ U ∨ x ∈ S ∨ x ∈ T) →
    (∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬ H.Adj x y) →
    min S.card T.card ≤ M * U.card

private noncomputable def boundarySize {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : ℕ :=
  {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ G.Adj e.1 e.2}.ncard

private def cheegerAbove {n : ℕ} (G : SimpleGraph (Fin n)) (c : ℝ) : Prop :=
  ∀ S : Finset (Fin n), 0 < S.card → 2 * S.card ≤ n →
    c * (S.card : ℝ) < (boundarySize G S : ℝ)

theorem OMA.solution : OMA.R_arxiv_2012_15502_R3.H2 := by
  classical
  intro n M H hs
  change sepBound H M at hs
  change cheegerAbove H (1 / ((M : ℝ)+2))
  intro S pos half
  let E := {e : Fin n × Fin n | e.1 ∈ S ∧ e.2 ∉ S ∧ H.Adj e.1 e.2}
  let U := E.toFinset.image Prod.fst
  have ub : U.card ≤ boundarySize H S := by
    change U.card ≤ E.ncard
    rw [Set.ncard_eq_toFinset_card']
    exact card_image_le
  have h := hs U (S \ U) Sᶜ (by
    intro x
    by_cases h : x ∈ U
    · exact .inl h
    by_cases g : x ∈ S
    · exact .inr (.inl (mem_sdiff.mpr ⟨g,h⟩))
    · exact .inr (.inr (mem_compl.mpr g))) (by
    intro x hx y hy
    obtain ⟨hxu,hxv⟩ := mem_sdiff.mp hx
    have hn := mem_compl.mp hy
    refine ⟨fun e => hn (e ▸ hxu),fun a => hxv ?_⟩
    exact mem_image.mpr ⟨(x,y),Set.mem_toFinset.mpr ⟨hxu,hn,a⟩,rfl⟩)
  have hc : (S \ U).card ≤ Sᶜ.card := by
    rw [card_compl,Fintype.card_fin]
    have := card_le_card (sdiff_subset (s := S) (t := U))
    omega
  rw [min_eq_left hc] at h
  have est : S.card ≤ (M+1) * boundarySize H S := by
    have := card_le_card_sdiff_add_card (s := S) (t := U)
    rw [add_mul,one_mul]
    exact this.trans (Nat.add_le_add (h.trans (Nat.mul_le_mul_left M ub)) ub)
  have strict : S.card < (M+2) * boundarySize H S := by
    have hp : 0 < boundarySize H S := by
      by_contra! hz
      rw [show boundarySize H S = 0 by omega,mul_zero] at est
      omega
    rw [show M+2 = M+1+1 by omega,add_mul,one_mul]
    omega
  rw [div_mul_eq_mul_div, one_mul, div_lt_iff₀ (by positivity),mul_comm]
  exact_mod_cast strict
