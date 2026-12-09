import OMAStatements.S_mo_423515
import Mathlib

namespace P423515

theorem lemA {X 𝕜 : Type*} [TopologicalSpace X] [Field 𝕜] [TopologicalSpace 𝕜] [T2Space 𝕜]
    (φ : X → 𝕜) (g : X → 𝕜) (hg : Continuous g) (c : 𝕜) (x0 : X) (hx0 : g x0 ≠ 0)
    (h : ∀ x, φ x * g x = c * g x) :
    ∃ U : Set X, IsOpen U ∧ U.Nonempty ∧ (φ '' U).Subsingleton := by
  refine ⟨{x | g x ≠ 0}, isOpen_ne_fun hg continuous_const, ⟨x0, hx0⟩, ?_⟩
  have key : ∀ x ∈ {x | g x ≠ 0}, φ x = c := fun x hx => mul_right_cancel₀ hx (h x)
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  rw [key a ha, key b hb]

theorem lemB {X : Type*} [TopologicalSpace X] [CompletelyRegularSpace X] (U : Set X)
    (hU : IsOpen U) (x0 : X) (hx0 : x0 ∈ U) :
    ∃ g : X → ℝ, Continuous g ∧ (∀ x, 0 ≤ g x ∧ g x ≤ 1) ∧ g x0 = 1 ∧
      ∀ x, x ∉ U → g x = 0 := by
  obtain ⟨f, hf, hfx, hfU⟩ := CompletelyRegularSpace.completely_regular_isOpen x0 U hU hx0
  refine ⟨fun x => 1 - (f x : ℝ), continuous_const.sub (continuous_subtype_val.comp hf),
    ?_, ?_, ?_⟩
  · intro x
    have h1 := (f x).2.1
    have h2 := (f x).2.2
    constructor <;> linarith
  · simp [hfx]
  · intro x hx
    have := hfU hx
    simp [this]

theorem distB (a b : ℝ) (ha : 0 ≤ a ∧ a ≤ 1) (hb : 0 ≤ b ∧ b ≤ 1) : dist a b ≤ 1 := by
  rw [Real.dist_eq, abs_le]; constructor <;> linarith [ha.1, ha.2, hb.1, hb.2]

theorem distA (a b : ℝ) : dist (Real.arctan a) (Real.arctan b) ≤ Real.pi := by
  rw [Real.dist_eq, abs_le]
  have := Real.arctan_lt_pi_div_two a
  have := Real.arctan_lt_pi_div_two b
  have := Real.neg_pi_div_two_lt_arctan a
  have := Real.neg_pi_div_two_lt_arctan b
  constructor <;> linarith

theorem distC (a b : ℝ) : dist (a : ℂ) (b : ℂ) = dist a b := by
  rw [Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real, Real.dist_eq, Real.norm_eq_abs]

end P423515

open P423515 in
theorem OMA.solution : type_of% @OMA.S_mo_423515.main := by
  intro X _ _
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · rintro ⟨f, hf⟩
    refine ⟨f, fun g c hfg => ?_⟩
    by_contra hg
    obtain ⟨x0, hx0⟩ : ∃ x, g x ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (ContinuousMap.ext h)
    obtain ⟨U, hU, hne, hs⟩ := lemA f g g.continuous c x0 hx0
      (fun x => by simpa using congrArg (fun k => k x) hfg)
    exact hf U hU hne hs
  · rintro ⟨f, hf⟩
    refine ⟨f, fun U hU hne hs => ?_⟩
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨g, hg, -, hgx0, hgU⟩ := lemB U hU x0 hx0
    have h := hf ⟨g, hg⟩ (f x0) (by
      ext x
      by_cases hx : x ∈ U
      · have : f x = f x0 := hs (Set.mem_image_of_mem f hx) (Set.mem_image_of_mem f hx0)
        simp [this]
      · simp [hgU x hx])
    have := congrArg (fun k => k x0) h
    simp [hgx0] at this
  · rintro ⟨f, hf⟩
    let F : BoundedContinuousFunction X ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨fun x => Real.arctan (f x), by fun_prop⟩ Real.pi
        (fun x y => distA (f x) (f y))
    have hF : ∀ U : Set X, IsOpen U → U.Nonempty → ¬ Set.Subsingleton (F '' U) := by
      intro U hU hne hs
      apply hf U hU hne
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact Real.arctan_injective (hs ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩)
    refine ⟨F, fun g c hfg => ?_⟩
    by_contra hg
    obtain ⟨x0, hx0⟩ : ∃ x, g x ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (BoundedContinuousFunction.ext h)
    obtain ⟨U, hU, hne, hs⟩ := lemA F g g.continuous c x0 hx0
      (fun x => by simpa using congrArg (fun k => k x) hfg)
    exact hF U hU hne hs
  · rintro ⟨F, hF⟩
    refine ⟨F.toContinuousMap, fun U hU hne hs => ?_⟩
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨g, hg, hg01, hgx0, hgU⟩ := lemB U hU x0 hx0
    let G : BoundedContinuousFunction X ℝ :=
      BoundedContinuousFunction.mkOfBound ⟨g, hg⟩ 1 (fun x y => distB _ _ (hg01 x) (hg01 y))
    have h := hF G (F x0) (by
      ext x
      by_cases hx : x ∈ U
      · have : F x = F x0 := hs (Set.mem_image_of_mem _ hx) (Set.mem_image_of_mem _ hx0)
        simp [G, this]
      · simp [G, hgU x hx])
    have := congrArg (fun k => k x0) h
    simp [G, hgx0] at this
  · rintro ⟨f, hf⟩
    let F : BoundedContinuousFunction X ℂ :=
      BoundedContinuousFunction.mkOfBound
        ⟨fun x => ((Real.arctan (f x) : ℝ) : ℂ), by fun_prop⟩ Real.pi
        (fun x y => (distC (Real.arctan (f x)) (Real.arctan (f y))).le.trans (distA (f x) (f y)))
    have hF : ∀ U : Set X, IsOpen U → U.Nonempty → ¬ Set.Subsingleton (F '' U) := by
      intro U hU hne hs
      apply hf U hU hne
      rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
      exact Real.arctan_injective (Complex.ofReal_injective (hs ⟨a, ha, rfl⟩ ⟨b, hb, rfl⟩))
    refine ⟨F, fun x => Complex.conj_ofReal (Real.arctan (f x)), fun g c hfg => ?_⟩
    by_contra hg
    obtain ⟨x0, hx0⟩ : ∃ x, g x ≠ 0 := by
      by_contra h
      push Not at h
      exact hg (BoundedContinuousFunction.ext h)
    obtain ⟨U, hU, hne, hs⟩ := lemA F g g.continuous c x0 hx0
      (fun x => by simpa using congrArg (fun k => k x) hfg)
    exact hF U hU hne hs
  · rintro ⟨F, hstar, hF⟩
    refine ⟨⟨fun x => (F x).re, by fun_prop⟩, fun U hU hne hs => ?_⟩
    obtain ⟨x0, hx0⟩ := hne
    obtain ⟨g, hg, hg01, hgx0, hgU⟩ := lemB U hU x0 hx0
    have hre : ∀ x, ((F x).re : ℂ) = F x := fun x => Complex.conj_eq_iff_re.mp (hstar x)
    let G : BoundedContinuousFunction X ℂ :=
      BoundedContinuousFunction.mkOfBound ⟨fun x => ((g x : ℝ) : ℂ), by fun_prop⟩ 1
        (fun x y => (distC (g x) (g y)).le.trans (distB _ _ (hg01 x) (hg01 y)))
    have h := hF G (F x0) (by
      ext x
      by_cases hx : x ∈ U
      · have h1 : (F x).re = (F x0).re :=
          hs (Set.mem_image_of_mem (fun x => (F x).re) hx)
            (Set.mem_image_of_mem (fun x => (F x).re) hx0)
        have : F x = F x0 := by rw [← hre x, ← hre x0, h1]
        simp [G, this]
      · simp [G, hgU x hx])
    have := congrArg (fun k => k x0) h
    simp [G, hgx0] at this
