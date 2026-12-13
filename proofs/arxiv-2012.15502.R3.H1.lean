import OMAReductions.R_arxiv_2012_15502_R3
import Mathlib
open Finset

private def sepBound {n : ℕ} (H : SimpleGraph (Fin n)) (M : ℕ) : Prop :=
  ∀ U S T : Finset (Fin n), (∀ x, x ∈ U ∨ x ∈ S ∨ x ∈ T) →
    (∀ x ∈ S, ∀ y ∈ T, x ≠ y ∧ ¬ H.Adj x y) →
    min S.card T.card ≤ M * U.card

private def blocks {n m : ℕ} (H : SimpleGraph (Fin n)) (Q : SimpleGraph (Fin m))
    (f : Fin n → Fin m) (B : ℕ) : Prop :=
  Function.Surjective f ∧
  (∀ i, (univ.filter fun x => f x = i).card ≤ B) ∧
  (∀ x y, f x = f y →
    Relation.ReflTransGen (fun u v => H.Adj u v ∧ f u = f v) x y) ∧
  ∀ i j, Q.Adj i j → ∃ x y, f x = i ∧ f y = j ∧ H.Adj x y

theorem OMA.solution : OMA.R_arxiv_2012_15502_R3.H1 := by
  intro n m B M H Q f hb hq
  change blocks H Q f B at hb
  obtain ⟨onto,small,conn,witness⟩ := hb
  change sepBound Q M at hq
  intro U S T cover apart
  let Z := U.image f
  let A := S.image f \ Z
  let C := T.image f \ Z
  have full (X Y : Finset (Fin n)) (all : ∀ x, x ∈ U ∨ x ∈ X ∨ x ∈ Y)
      (no : ∀ x ∈ X, ∀ y ∈ Y, ¬ H.Adj x y)
      (i) (hi : i ∈ X.image f \ Z) (y) (hy : f y = i) : y ∈ X := by
    obtain ⟨hm,hz⟩ := mem_sdiff.mp hi
    obtain ⟨x,hx,he⟩ := mem_image.mp hm
    have grow : ∀ z, Relation.ReflTransGen (fun u v => H.Adj u v ∧ f u = f v) x z →
        z ∈ X ∧ f z = i := by
      intro z path
      induction path with
      | refl => exact ⟨hx,he⟩
      | @tail a b _ step ih =>
        have eb := step.2.symm.trans ih.2
        refine ⟨?_,eb⟩
        rcases all b with hu|h|h
        · exact (hz (mem_image.mpr ⟨b,hu,eb⟩)).elim
        · exact h
        · exact (no a ih.1 b h step.1).elim
    exact (grow y (conn x y (he.trans hy.symm))).1
  have lower := hq Z A C (by
    intro i
    obtain ⟨x,rfl⟩ := onto i
    by_cases hz : f x ∈ Z
    · exact .inl hz
    right
    rcases cover x with h|h|h
    · exact (hz (mem_image_of_mem f h)).elim
    · exact .inl (mem_sdiff.mpr ⟨mem_image_of_mem f h,hz⟩)
    · exact .inr (mem_sdiff.mpr ⟨mem_image_of_mem f h,hz⟩)) (by
    intro i hi j hj
    have s := full S T cover (fun x hx y hy => (apart x hx y hy).2) i hi
    have t := full T S (fun x => (cover x).imp_right Or.symm)
      (fun x hx y hy adj => (apart y hy x hx).2 adj.symm) j hj
    constructor
    · intro e
      obtain ⟨x,hx⟩ := onto i
      exact (apart x (s x hx) x (t x (hx.trans e))).1 rfl
    · intro adj
      obtain ⟨x,y,hx,hy,a⟩ := witness i j adj
      exact (apart x (s x hx) y (t y hy)).2 a)
  have bound (X : Finset (Fin n)) (h : (X.image f \ Z).card ≤ M * Z.card) :
      X.card ≤ B * (M+1) * U.card := by
    have hz : Z.card ≤ U.card := card_image_le
    have hc : (X.image f).card ≤ (M+1) * U.card := by
      have := le_trans h (Nat.mul_le_mul_left M hz)
      rw [add_mul,one_mul]
      have := card_le_card_sdiff_add_card (s := X.image f) (t := Z)
      omega
    rw [mul_assoc]
    refine le_trans (card_le_mul_card_image (f := f) X B ?_) (Nat.mul_le_mul_left B hc)
    intro i _
    exact le_trans (card_le_card (filter_subset_filter _ (subset_univ _))) (small i)
  rcases min_le_iff.mp lower with h|h
  · exact le_trans (min_le_left _ _) (bound S h)
  · exact le_trans (min_le_right _ _) (bound T h)
