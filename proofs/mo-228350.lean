import OMAStatements.S_mo_228350
import Mathlib

/-!
Take D a b f to mean that f is constant on [a, b], and J a b f := (b - a) * min (f a) (2 * f a).
All axioms hold since only the value f a matters, and min k (2 k) = k for k ≥ 0.
Additivity fails for f = 1, g = -1 on [0, 1]: J (f + g) = 0 but J f + J g = 1 - 2 = -1.
-/

theorem OMA.solution : type_of% @OMA.S_mo_228350.main := by
  refine ⟨fun a b f => ∃ k : ℝ, ∀ x ∈ Set.Icc a b, f x = k,
    fun a b f => (b - a) * min (f a) (2 * f a), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b f g hab h
    have ha : a ∈ Set.Icc a b := ⟨le_refl a, hab⟩
    refine ⟨⟨fun ⟨k, hk⟩ => ⟨k, fun x hx => (h hx).symm.trans (hk x hx)⟩,
      fun ⟨k, hk⟩ => ⟨k, fun x hx => (h hx).trans (hk x hx)⟩⟩, ?_⟩
    show (b - a) * min (f a) (2 * f a) = (b - a) * min (g a) (2 * g a)
    rw [h ha]
  · intro a b k _ hk
    refine ⟨⟨k, fun _ _ => rfl⟩, ?_⟩
    show (b - a) * min k (2 * k) = (b - a) * k
    rw [min_eq_left (by linarith)]
  · intro a a' b' b f h1 _ h3 ⟨k, hk⟩
    exact ⟨k, fun x hx => hk x ⟨h1.trans hx.1, hx.2.trans h3⟩⟩
  · intro a b f g hab _ _ h
    show (b - a) * min (f a) (2 * f a) ≤ (b - a) * min (g a) (2 * g a)
    have hfg := h a ⟨le_refl a, hab⟩
    exact mul_le_mul_of_nonneg_left (min_le_min hfg (by linarith)) (by linarith)
  · intro a b c f hab hbc ⟨k, hk⟩
    show (c - a) * min (f a) (2 * f a)
      = (b - a) * min (f a) (2 * f a) + (c - b) * min (f b) (2 * f b)
    rw [hk a ⟨le_refl a, hab.trans hbc⟩, hk b ⟨hab, hbc⟩]
    ring
  · refine ⟨0, 1, fun _ => 1, fun _ => -1, one_pos, ⟨1, fun _ _ => rfl⟩,
      ⟨-1, fun _ _ => rfl⟩, ⟨0, fun _ _ => by norm_num⟩, ?_⟩
    show (1 - 0) * min ((1 : ℝ) + -1) (2 * ((1 : ℝ) + -1))
      ≠ (1 - 0) * min (1 : ℝ) (2 * 1) + (1 - 0) * min (-1 : ℝ) (2 * -1)
    rw [min_eq_left (by norm_num : (1 : ℝ) ≤ 2 * 1),
      min_eq_right (by norm_num : (2 : ℝ) * -1 ≤ -1)]
    norm_num
