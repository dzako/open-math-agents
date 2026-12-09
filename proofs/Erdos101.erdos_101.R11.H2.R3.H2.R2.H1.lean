import OMAReductions.R_Erdos101_erdos_101_R11_H2_R3_H2_R2
import Mathlib

-- Step Erdos101.erdos_101.R11.H2.R3.H2.R2.H1: shear the plane generically so that all points have
-- distinct abscissae, then dualize: the point (a, b) becomes the line y = a x - b.

open scoped Classical

namespace E101Dual

noncomputable section

def ax (t : ℝ) (w : ℂ) : ℝ := w.re + t * w.im
def dual (t : ℝ) (w : ℂ) : ℝ × ℝ := (ax t w, -w.im)

lemma cross_eq (t : ℝ) (a b c : ℂ) :
    ((b - a) * starRingEnd ℂ (c - a)).im =
      -((ax t b - ax t a) * (c.im - a.im) - (b.im - a.im) * (ax t c - ax t a)) := by
  simp [ax, Complex.mul_im, Complex.conj_re, Complex.conj_im]
  ring

/-- Points on one sheared line `im = x * ax + y'` form a collinear set. -/
lemma on_line_collinear (t x c : ℝ) (a b d : ℂ) (ha : a.im = x * ax t a + c)
    (hb : b.im = x * ax t b + c) (hd : d.im = x * ax t d + c) :
    ((b - a) * starRingEnd ℂ (d - a)).im = 0 := by
  rw [cross_eq t]
  have e1 : b.im - a.im = x * (ax t b - ax t a) := by linarith
  have e2 : d.im - a.im = x * (ax t d - ax t a) := by linarith
  rw [e1, e2]; ring

lemma card_le_four {W : Finset ℂ}
    (h5 : ∀ G : Finset ℂ, G ⊆ W → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, ((b-a) * starRingEnd ℂ (c-a)).im = 0))
    (t x c : ℝ) : (W.filter (fun w => w.im = x * ax t w + c)).card ≤ 4 := by
  by_contra hc
  push Not at hc
  obtain ⟨G, hG, hG5⟩ := Finset.exists_subset_card_eq (show 5 ≤ _ from hc)
  apply h5 G (hG.trans (Finset.filter_subset _ _)) hG5
  intro a ha b hb d hd
  have := fun w (hw : w ∈ G) => (Finset.mem_filter.1 (hG hw)).2
  exact on_line_collinear t x c a b d (this a ha) (this b hb) (this d hd)

lemma generic (W : Finset ℂ) : ∃ t : ℝ, ∀ w1 ∈ W, ∀ w2 ∈ W, ax t w1 = ax t w2 → w1 = w2 := by
  obtain ⟨t, ht⟩ := Infinite.exists_notMem_finset
    ((W ×ˢ W).image (fun p : ℂ × ℂ => -(p.1.re - p.2.re) / (p.1.im - p.2.im)))
  refine ⟨t, fun w1 h1 w2 h2 he => ?_⟩
  unfold ax at he
  by_cases him : w1.im = w2.im
  · apply Complex.ext _ him
    rw [him] at he; linarith
  · exfalso
    apply ht
    refine Finset.mem_image.2 ⟨(w1, w2), Finset.mem_product.2 ⟨h1, h2⟩, ?_⟩
    have hne : w1.im - w2.im ≠ 0 := sub_ne_zero.2 him
    simp only
    rw [div_eq_iff hne]
    linarith

/-- The line through two points with distinct sheared abscissae, as (slope, intercept). -/
def lineOf (t : ℝ) (f1 f2 : ℂ) : ℝ × ℝ :=
  ((f2.im - f1.im) / (ax t f2 - ax t f1), f1.im - (f2.im - f1.im) / (ax t f2 - ax t f1) * ax t f1)

lemma on_lineOf (t : ℝ) {f1 f2 f : ℂ} (h12 : ax t f1 ≠ ax t f2)
    (hcol : ((f2 - f1) * starRingEnd ℂ (f - f1)).im = 0) :
    f.im = (lineOf t f1 f2).1 * ax t f + (lineOf t f1 f2).2 := by
  rw [cross_eq t] at hcol
  have hne : ax t f2 - ax t f1 ≠ 0 := sub_ne_zero.2 (Ne.symm h12)
  simp only [lineOf]
  field_simp
  linear_combination (-1 : ℝ) * hcol

/-- Dual point of a four-point set. -/
def dpt (t : ℝ) (F : Finset ℂ) : ℝ × ℝ :=
  if h : ∃ p : ℂ × ℂ, p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2 then
    ((lineOf t h.choose.1 h.choose.2).1, -(lineOf t h.choose.1 h.choose.2).2)
  else 0

theorem dual_main :
  ∀ (W : Finset ℂ) (Q : Finset (Finset ℂ)),
    (∀ G : Finset ℂ, G ⊆ W → G.card = 5 →
      ¬ (∀ a ∈ G, ∀ b ∈ G, ∀ c ∈ G, ((b-a) * starRingEnd ℂ (c-a)).im = 0)) →
    (∀ F ∈ Q, F ⊆ W ∧ F.card = 4 ∧
      ∀ a ∈ F, ∀ b ∈ F, ∀ c ∈ F, ((b-a) * starRingEnd ℂ (c-a)).im = 0) →
    ∃ L V : Finset (ℝ × ℝ), L.card = W.card ∧ V.card = Q.card ∧
      Set.InjOn Prod.fst (L : Set (ℝ × ℝ)) ∧
      (∀ x y : ℝ, (L.filter (fun l => y = l.1 * x + l.2)).card ≤ 4) ∧
      ∀ p ∈ V, (L.filter (fun l => p.2 = l.1 * p.1 + l.2)).card = 4 := by
  intro W Q h5 hQ
  obtain ⟨t, ht⟩ := generic W
  have dinj : Set.InjOn (dual t) (W : Set ℂ) := by
    intro w1 h1 w2 h2 he
    exact ht w1 h1 w2 h2 (congrArg Prod.fst he)
  -- the dual lines through (x, y) are the points on the line im = x * ax - y
  have hfil : ∀ x y : ℝ, (W.image (dual t)).filter (fun l => y = l.1 * x + l.2) =
      (W.filter (fun w => w.im = x * ax t w + -y)).image (dual t) := by
    intro x y
    ext l
    simp only [Finset.mem_filter, Finset.mem_image, dual]
    constructor
    · rintro ⟨⟨w, hw, rfl⟩, he⟩
      exact ⟨w, ⟨hw, by simp only at he; linarith⟩, rfl⟩
    · rintro ⟨w, ⟨hw, he⟩, rfl⟩
      exact ⟨⟨w, hw, rfl⟩, by simp only; linarith⟩
  have hcard : ∀ x y : ℝ, ((W.image (dual t)).filter (fun l => y = l.1 * x + l.2)).card =
      (W.filter (fun w => w.im = x * ax t w + -y)).card := by
    intro x y
    rw [hfil, Finset.card_image_of_injOn]
    intro a ha b hb hab
    exact dinj (Finset.mem_filter.1 ha).1 (Finset.mem_filter.1 hb).1 hab
  -- each F in Q lies on the line of its dual point
  have hF : ∀ F ∈ Q, ∀ f ∈ F, f.im = (dpt t F).1 * ax t f + -(dpt t F).2 := by
    intro F hFQ f hf
    obtain ⟨hFW, hF4, hcol⟩ := hQ F hFQ
    have hex : ∃ p : ℂ × ℂ, p.1 ∈ F ∧ p.2 ∈ F ∧ p.1 ≠ p.2 := by
      obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.1 (by rw [hF4]; norm_num)
      exact ⟨(a, b), ha, hb, hab⟩
    obtain ⟨h1, h2, h12⟩ := hex.choose_spec
    have hax : ax t hex.choose.1 ≠ ax t hex.choose.2 := fun he =>
      h12 (ht _ (hFW h1) _ (hFW h2) he)
    have := on_lineOf t hax (hcol _ h1 _ h2 f hf)
    simp only [dpt, dif_pos hex, neg_neg]
    exact this
  have hsub : ∀ F ∈ Q, F ⊆ W.filter (fun w => w.im = (dpt t F).1 * ax t w + -(dpt t F).2) := by
    intro F hFQ f hf
    exact Finset.mem_filter.2 ⟨(hQ F hFQ).1 hf, hF F hFQ f hf⟩
  have heqF : ∀ F ∈ Q, W.filter (fun w => w.im = (dpt t F).1 * ax t w + -(dpt t F).2) = F := by
    intro F hFQ
    symm
    apply Finset.eq_of_subset_of_card_le (hsub F hFQ)
    rw [(hQ F hFQ).2.1]
    exact card_le_four h5 t _ _
  refine ⟨W.image (dual t), Q.image (dpt t), ?_, ?_, ?_, ?_, ?_⟩
  · exact Finset.card_image_of_injOn dinj
  · apply Finset.card_image_of_injOn
    intro F1 h1 F2 h2 he
    rw [← heqF F1 h1, ← heqF F2 h2, he]
  · intro l1 h1 l2 h2 he
    obtain ⟨w1, hw1, rfl⟩ := Finset.mem_image.1 h1
    obtain ⟨w2, hw2, rfl⟩ := Finset.mem_image.1 h2
    rw [ht w1 hw1 w2 hw2 he]
  · intro x y
    rw [hcard]
    exact card_le_four h5 t _ _
  · intro p hp
    obtain ⟨F, hFQ, rfl⟩ := Finset.mem_image.1 hp
    rw [hcard, heqF F hFQ]
    exact (hQ F hFQ).2.1

end

end E101Dual

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R11_H2_R3_H2_R2.H1 :=
  E101Dual.dual_main
