import OMAStatements.S_mo_201516

-- Problem: On a permutation module for GL(n,q)
-- Upstream: formal-conjectures statements/mo-201516.lean:0 (declaration OMA.S_mo_201516.main)
-- Credit: @LeGenAI
-- Prove EXACTLY this target. No sorry, no axiom, no native_decide.

/-! Outline. Write a full rank `n × r` matrix as the tuple `w : Fin r → F ^ n` of its columns, and
let `f` lie in an invariant subspace inside the kernel of `T`. Extend `f` by zero to all tuples.

1. Invariance gives `∑_{P B = 1} f B = 0` for every `r × n` matrix `P` that is the top block of an
   invertible matrix, and every matrix with independent rows is such a block (`row_completion`).
   In terms of a surjective linear map `π : F ^ n → F ^ r`: the sum of `f` over the tuples `w`
   with `π (w i) = e i` vanishes.
2. Tower (`towerP`, `tower`). For a surjection `π : F ^ n → U` and an independent tuple `u` in `U`
   the sum of `f` over the tuples `w` with `π ∘ w = u` vanishes. This is step 1 when
   `dim U = r`, and Lemma G passes from `dim U = m` to `dim U = m + 1`. For `U = F ^ n` it says
   `f w = 0`.
3. Lemma G (`lemG`). Let `dim W ≥ r + 1` and let `z` be a function on `r`-tuples of `W` whose sum
   over `{(w i + ξ i • ℓ) : ξ ∈ F ^ r}` vanishes whenever `w` together with `ℓ` is independent.
   Then `z w = 0` for independent `w`. Proof by induction on `r`:
   * (`planar`, `line_sum`, `claim2`) for independent `w`, `x ≠ 0` and `b = ∑ x i • w i`, the sum
     of `z` over the tuples `u ≡ w` modulo `b` with `∑ x i • u i = b` vanishes. In `W / b` the
     sums over the tuples with prescribed images satisfy the hypothesis for `r - 1`: the sums
     `S p` along the points `p` of a plane add up to zero on every line that misses the origin,
     and summing over the lines through `b` gives `q • S b = 0`;
   * (`allcos`) hence the sum of `z`, extended by zero, over every coset `w + F ^ r ⊗ ℓ`, `ℓ ≠ 0`,
     vanishes;
   * (`fourier`) every additive character of `W ^ r` is trivial on `F ^ r ⊗ ℓ` for some `ℓ ≠ 0`,
     because `|W| > |F| ^ r`, so all Fourier coefficients of `z` vanish. -/

namespace OMA.P201516

section LemmaG

variable {F : Type} [Field F] [Fintype F]

omit [Fintype F] in
theorem smul_inj' {W : Type} [AddCommGroup W] [Module F W] {ℓ : W} (hℓ : ℓ ≠ 0) {a b : F}
    (h : a • ℓ = b • ℓ) : a = b := by
  have h0 : (a - b) • ℓ = 0 := by rw [sub_smul, h, sub_self]
  rcases smul_eq_zero.1 h0 with h1 | h1
  · exact sub_eq_zero.1 h1
  · exact absurd h1 hℓ

/-- A coset of the tuples `ξ ⊗ ℓ`, written with parameters and as a set. -/
theorem par {ι W : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module F W] [Fintype W]
    (φ : (ι → W) → ℂ) (w : ι → W) {ℓ : W} (hℓ : ℓ ≠ 0)
    [∀ u : ι → W, Decidable (∀ i, u i - w i ∈ Submodule.span F {ℓ})] :
    ∑ ξ : ι → F, φ (fun i => w i + ξ i • ℓ) =
      ∑ u : ι → W, (if ∀ i, u i - w i ∈ Submodule.span F {ℓ} then φ u else 0) := by
  rw [← Finset.sum_filter]
  refine Finset.sum_bij (fun ξ _ => fun i => w i + ξ i • ℓ) ?_ ?_ ?_ ?_
  · intro ξ _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun i => ?_⟩
    rw [add_sub_cancel_left]
    exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ℓ)
  · intro ξ _ ξ' _ h
    funext i
    have h1 := congrFun h i
    exact smul_inj' hℓ (add_left_cancel h1)
  · intro u hu
    rw [Finset.mem_filter] at hu
    choose ξ hξ using fun i => Submodule.mem_span_singleton.1 (hu.2 i)
    refine ⟨ξ, Finset.mem_univ _, ?_⟩
    funext i
    rw [hξ i]; abel
  · intro ξ _; rfl

/-- Averaging over a group of translations. -/
theorem avg {ι W : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module F W] [Fintype W]
    (c z : (ι → W) → ℂ) (d : W)
    (hc : ∀ (u : ι → W) (ξ : ι → F), c (fun i => u i + ξ i • d) = c u)
    (hz : ∀ u : ι → W, c u ≠ 0 → ∑ ξ : ι → F, z (fun i => u i + ξ i • d) = 0) :
    ∑ u : ι → W, c u * z u = 0 := by
  have h1 : ∀ ξ : ι → F,
      ∑ u : ι → W, c u * z u = ∑ u : ι → W, c u * z (fun i => u i + ξ i • d) := by
    intro ξ
    symm
    refine Fintype.sum_equiv (Equiv.addRight (fun i => ξ i • d : ι → W)) _ _ (fun u => ?_)
    have he : (Equiv.addRight (fun i => ξ i • d : ι → W)) u = fun i => u i + ξ i • d := rfl
    rw [he, hc]
  have h2 : ∑ ξ : ι → F, ∑ u : ι → W, c u * z u = 0 := by
    calc ∑ ξ : ι → F, ∑ u : ι → W, c u * z u
        = ∑ ξ : ι → F, ∑ u : ι → W, c u * z (fun i => u i + ξ i • d) :=
          Finset.sum_congr rfl (fun ξ _ => h1 ξ)
      _ = ∑ u : ι → W, ∑ ξ : ι → F, c u * z (fun i => u i + ξ i • d) := Finset.sum_comm
      _ = 0 := Finset.sum_eq_zero (fun u _ => by
          rw [← Finset.mul_sum]
          by_cases h : c u = 0
          · rw [h, zero_mul]
          · rw [hz u h, mul_zero])
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h2
  have h3 : (Fintype.card (ι → F) : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  exact (mul_eq_zero.1 h2).resolve_left h3

theorem avgA {ι W : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module F W] [Fintype W]
    (A : (ι → W) → Prop) [∀ u, Decidable (A u)] (z : (ι → W) → ℂ) (d : W)
    (hA : ∀ (u : ι → W) (ξ : ι → F), A u → A (fun i => u i + ξ i • d))
    (hz : ∀ u : ι → W, A u → ∑ ξ : ι → F, z (fun i => u i + ξ i • d) = 0) :
    ∑ u : ι → W, (if A u then z u else 0) = 0 := by
  have hiff : ∀ (u : ι → W) (ξ : ι → F), A (fun i => u i + ξ i • d) ↔ A u := by
    intro u ξ
    constructor
    · intro h
      have h' := hA _ (fun i => - ξ i) h
      have e : (fun i => (u i + ξ i • d) + (- ξ i) • d) = u := by
        funext i; rw [neg_smul]; abel
      rwa [e] at h'
    · exact hA u ξ
  have h0 := avg (F := F) (fun u => if A u then (1 : ℂ) else 0) z d
    (fun u ξ => by simp only [hiff])
    (fun u hu => hz u (by by_contra h; exact hu (if_neg h)))
  refine Eq.trans (Finset.sum_congr rfl (fun u _ => ?_)) h0
  by_cases h : A u
  · rw [if_pos h, if_pos h, one_mul]
  · rw [if_neg h, if_neg h, zero_mul]

/-- Summing fibre sums. -/
theorem fiber_swap {α β : Type} [Fintype α] [Fintype β] (g : α → β) (Q : β → Prop) (R : α → Prop)
    (φ : α → ℂ) [∀ b, Decidable (Q b)] [∀ a b, Decidable (R a ∧ g a = b)]
    [∀ a, Decidable (R a ∧ Q (g a))] :
    ∑ b : β, (if Q b then ∑ a : α, (if R a ∧ g a = b then φ a else 0) else 0) =
      ∑ a : α, (if R a ∧ Q (g a) then φ a else 0) := by
  classical
  have h1 : ∀ b : β, (if Q b then ∑ a : α, (if R a ∧ g a = b then φ a else 0) else 0) =
      ∑ a : α, (if R a ∧ g a = b ∧ Q b then φ a else 0) := by
    intro b
    by_cases hb : Q b
    · rw [if_pos hb]
      exact Finset.sum_congr rfl (fun a _ => if_congr (by simp [hb]) rfl rfl)
    · rw [if_neg hb]
      exact (Finset.sum_eq_zero (fun a _ => if_neg (fun h => hb h.2.2))).symm
  rw [Finset.sum_congr rfl (fun b _ => h1 b), Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a _ => ?_)
  rw [Finset.sum_eq_single (g a)]
  · exact if_congr (by simp) rfl rfl
  · intro b _ hb
    rw [if_neg]
    rintro ⟨_, h, _⟩
    exact hb h.symm
  · intro h; exact absurd (Finset.mem_univ _) h

/-- `w` is linearly independent and `ℓ` is not in its span. -/
def Ind2 (F : Type) [Field F] {ι W : Type} [Fintype ι] [AddCommGroup W] [Module F W]
    (w : ι → W) (ℓ : W) : Prop :=
  ∀ (c : ι → F) (γ : F), ∑ i, c i • w i + γ • ℓ = 0 → (∀ i, c i = 0) ∧ γ = 0

omit [Fintype F] in
theorem Ind2.li {ι W : Type} [Fintype ι] [AddCommGroup W] [Module F W] {w : ι → W} {ℓ : W}
    (h : Ind2 F w ℓ) : LinearIndependent F w :=
  Fintype.linearIndependent_iff.2 (fun c hc => (h c 0 (by rw [hc, zero_smul, add_zero])).1)

omit [Fintype F] in
theorem Ind2.coset {ι W : Type} [Fintype ι] [AddCommGroup W] [Module F W] {w : ι → W} {ℓ : W}
    (h : Ind2 F w ℓ) {u : ι → W} (hu : ∀ i, u i - w i ∈ Submodule.span F {ℓ}) : Ind2 F u ℓ := by
  choose ξ hξ using fun i => Submodule.mem_span_singleton.1 (hu i)
  intro c γ hc
  have hu' : ∀ i, u i = w i + ξ i • ℓ := fun i => by rw [hξ i]; abel
  have key : ∑ i, c i • w i + (∑ i, c i * ξ i + γ) • ℓ = 0 := by
    rw [← hc]
    simp only [hu', smul_add, Finset.sum_add_distrib, smul_smul, add_smul, Finset.sum_smul]
    abel
  obtain ⟨h1, h2⟩ := h c _ key
  refine ⟨h1, ?_⟩
  simpa [h1] using h2

/-- Vanishing of all sums over cosets of `ξ ⊗ ℓ` forces `z = 0`. -/
theorem fourier {ι W : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module F W] [Fintype W]
    (z : (ι → W) → ℂ) (hdim : Fintype.card ι + 1 ≤ Module.finrank F W)
    (hall : ∀ (w : ι → W) (ℓ : W), ℓ ≠ 0 → ∑ ξ : ι → F, z (fun i => w i + ξ i • ℓ) = 0) :
    ∀ u, z u = 0 := by
  classical
  have step1 : ∀ χ : AddChar (ι → W) ℂ, ∑ u : ι → W, χ u * z u = 0 := by
    intro χ
    let φ : W → AddChar (ι → F) ℂ := fun ℓ =>
      { toFun := fun ξ => χ (fun i => ξ i • ℓ)
        map_zero_eq_one' := by
          have h0 : (fun i => (0 : ι → F) i • ℓ) = (0 : ι → W) := by funext i; simp
          rw [h0]; exact χ.map_zero_eq_one
        map_add_eq_mul' := fun ξ ξ' => by
          rw [← χ.map_add_eq_mul]
          congr 1
          funext i
          simp [add_smul] }
    have hcard : Fintype.card (AddChar (ι → F) ℂ) < Fintype.card W := by
      rw [AddChar.card_eq, Fintype.card_fun, Module.card_eq_pow_finrank (K := F) (V := W)]
      exact Nat.pow_lt_pow_right Fintype.one_lt_card (by omega)
    obtain ⟨ℓ₁, ℓ₂, hne, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt φ hcard
    have hℓ : ℓ₁ - ℓ₂ ≠ 0 := sub_ne_zero.2 hne
    have hχ : ∀ ξ : ι → F, χ (fun i => ξ i • (ℓ₁ - ℓ₂)) = 1 := by
      intro ξ
      have h1 : χ (fun i => ξ i • ℓ₁) = χ (fun i => ξ i • ℓ₂) := DFunLike.congr_fun heq ξ
      have h2 : (fun i => ξ i • ℓ₁) = (fun i => ξ i • (ℓ₁ - ℓ₂)) + (fun i => ξ i • ℓ₂) := by
        funext i; simp [smul_sub]
      rw [h2, χ.map_add_eq_mul] at h1
      have h3 : χ (fun i => ξ i • ℓ₂) ≠ 0 := (χ.val_isUnit _).ne_zero
      exact mul_right_cancel₀ h3 (by rw [h1, one_mul])
    refine avg (F := F) (fun u => χ u) z (ℓ₁ - ℓ₂) (fun u ξ => ?_) (fun u _ => hall u _ hℓ)
    have h4 : (fun i => u i + ξ i • (ℓ₁ - ℓ₂)) = u + (fun i => ξ i • (ℓ₁ - ℓ₂)) := rfl
    rw [h4, χ.map_add_eq_mul, hχ, mul_one]
  intro u₀
  have key : ∑ u : ι → W, (∑ χ : AddChar (ι → W) ℂ, χ (u - u₀)) * z u = 0 := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun χ _ => ?_)
    have h5 : ∀ u, χ (u - u₀) * z u = χ (-u₀) * (χ u * z u) := by
      intro u
      rw [sub_eq_add_neg, χ.map_add_eq_mul]; ring
    rw [Finset.sum_congr rfl (fun u _ => h5 u), ← Finset.mul_sum, step1 χ, mul_zero]
  simp_rw [AddChar.sum_apply_eq_ite, sub_eq_zero, ite_mul, zero_mul] at key
  rw [Finset.sum_ite_eq', if_pos (Finset.mem_univ _)] at key
  exact (mul_eq_zero.1 key).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

omit [Fintype F] in
/-- The tuples in the family below are independent together with the direction `d`. -/
theorem ind_claim {ι W : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module F W]
    (i₀ : ι) (x : ι → F) (hx : x i₀ ≠ 0) (C : {i // i ≠ i₀} → W) (p d : W)
    (hind : ∀ (c : {i // i ≠ i₀} → F) (α β : F),
      ∑ i, c i • C i + α • p + β • d = 0 → (∀ i, c i = 0) ∧ α = 0 ∧ β = 0)
    (u : ι → W) (hu1 : ∃ t : F, ∑ i, x i • u i = p + t • d)
    (hu2 : ∀ i : {i // i ≠ i₀}, ∃ α β : F, u i = C i + α • p + β • d) :
    Ind2 F u d := by
  obtain ⟨t, ht⟩ := hu1
  choose a b hab using hu2
  intro c γ h
  rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀] at h ht
  set lam := c i₀ / x i₀ with hlam
  have hc0 : c i₀ = lam * x i₀ := by rw [hlam]; field_simp
  have e2 : ∑ i : {i // i ≠ i₀}, (c i - lam * x i) • u i =
      ∑ i : {i // i ≠ i₀}, c i • u i - lam • ∑ i : {i // i ≠ i₀}, x i • u i := by
    rw [Finset.smul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun i _ => by module)
  have key : ∑ i : {i // i ≠ i₀}, (c i - lam * x i) • C i
      + (lam + ∑ i : {i // i ≠ i₀}, (c i - lam * x i) * a i) • p
      + (lam * t + γ + ∑ i : {i // i ≠ i₀}, (c i - lam * x i) * b i) • d = 0 := by
    have e1 : ∀ i : {i // i ≠ i₀}, (c i - lam * x i) • C i =
        (c i - lam * x i) • u i - ((c i - lam * x i) * a i) • p
          - ((c i - lam * x i) * b i) • d := by
      intro i; rw [hab i]; module
    rw [Finset.sum_congr rfl (fun i _ => e1 i), Finset.sum_sub_distrib, Finset.sum_sub_distrib,
      ← Finset.sum_smul, ← Finset.sum_smul, e2]
    rw [hc0] at h
    linear_combination (norm := module) h - lam • ht
  obtain ⟨h1, h2, h3⟩ := hind _ _ _ key
  have hl : lam = 0 := by simpa [h1] using h2
  have hg : γ = 0 := by
    simp only [h1, zero_mul, Finset.sum_const_zero, add_zero] at h3
    rw [hl, zero_mul, zero_add] at h3
    exact h3
  refine ⟨fun i => ?_, hg⟩
  by_cases hi : i = i₀
  · rw [hi, hc0, hl, zero_mul]
  · have h4 := h1 ⟨i, hi⟩
    simpa [hl] using h4

open Classical in
/-- The constrained sum used in the planar argument. -/
noncomputable def Ssum {ι W : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module F W]
    [Fintype W] (i₀ : ι) (x : ι → F) (C : {i // i ≠ i₀} → W) (P : Submodule F W)
    (z : (ι → W) → ℂ) (p : W) : ℂ :=
  ∑ u : ι → W, if (∑ i, x i • u i = p ∧ ∀ i : {i // i ≠ i₀}, u i - C i ∈ P) then z u else 0

open Classical in
theorem line_sum {ι W : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module F W]
    [Fintype W] (i₀ : ι) (x : ι → F) (hx : x i₀ ≠ 0) (C : {i // i ≠ i₀} → W) (P : Submodule F W)
    (z : (ι → W) → ℂ)
    (hH : ∀ (w : ι → W) (ℓ : W), Ind2 F w ℓ →
      ∑ u : ι → W, (if ∀ i, u i - w i ∈ Submodule.span F {ℓ} then z u else 0) = 0)
    (p d : W) (hd : d ∈ P) (hP : ∀ v ∈ P, ∃ α β : F, v = α • p + β • d)
    (hind : ∀ (c : {i // i ≠ i₀} → F) (α β : F),
      ∑ i, c i • C i + α • p + β • d = 0 → (∀ i, c i = 0) ∧ α = 0 ∧ β = 0) :
    ∑ t : F, Ssum i₀ x C P z (p + t • d) = 0 := by
  have hd0 : d ≠ 0 := by
    rintro rfl
    have h1 := (hind 0 0 1 (by simp)).2.2
    exact one_ne_zero h1
  unfold Ssum
  rw [Finset.sum_comm]
  have hrw : ∀ u : ι → W,
      ∑ t : F, (if (∑ i, x i • u i = p + t • d ∧ ∀ i : {i // i ≠ i₀}, u i - C i ∈ P)
        then z u else 0) =
      if ((∃ t : F, ∑ i, x i • u i = p + t • d) ∧ ∀ i : {i // i ≠ i₀}, u i - C i ∈ P)
        then z u else 0 := by
    intro u
    by_cases hA : (∃ t : F, ∑ i, x i • u i = p + t • d) ∧ ∀ i : {i // i ≠ i₀}, u i - C i ∈ P
    · obtain ⟨⟨t₀, ht₀⟩, hR⟩ := hA
      rw [if_pos ⟨⟨t₀, ht₀⟩, hR⟩, Finset.sum_eq_single t₀]
      · rw [if_pos ⟨ht₀, hR⟩]
      · intro t _ htne
        rw [if_neg]
        rintro ⟨h, _⟩
        apply htne
        rw [ht₀] at h
        exact smul_inj' hd0 (add_left_cancel h).symm
      · intro h; exact absurd (Finset.mem_univ _) h
    · rw [if_neg hA]
      refine Finset.sum_eq_zero (fun t _ => if_neg ?_)
      rintro ⟨h, hR⟩
      exact hA ⟨⟨t, h⟩, hR⟩
  rw [Finset.sum_congr rfl (fun u _ => hrw u)]
  refine avgA (F := F)
    (fun u => (∃ t : F, ∑ i, x i • u i = p + t • d) ∧ ∀ i : {i // i ≠ i₀}, u i - C i ∈ P)
    z d ?_ ?_
  · rintro u ξ ⟨⟨t, ht⟩, hR⟩
    refine ⟨⟨t + ∑ i, x i * ξ i, ?_⟩, fun i => ?_⟩
    · simp only [smul_add, Finset.sum_add_distrib, ht, smul_smul, add_smul, Finset.sum_smul]
      abel
    · have h1 : u i + ξ i • d - C i = (u i - C i) + ξ i • d := by abel
      rw [h1]
      exact P.add_mem (hR i) (P.smul_mem _ hd)
  · rintro u ⟨⟨t, ht⟩, hR⟩
    rw [par z u hd0]
    refine hH u d (ind_claim i₀ x hx C p d hind u ⟨t, ht⟩ (fun i => ?_))
    obtain ⟨α, β, hαβ⟩ := hP _ (hR i)
    exact ⟨α, β, by rw [add_assoc, ← hαβ]; abel⟩

open Classical in
theorem planar {ι W : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module F W]
    [Fintype W] (i₀ : ι) (x : ι → F) (hx : x i₀ ≠ 0) (C : {i // i ≠ i₀} → W)
    (z : (ι → W) → ℂ)
    (hH : ∀ (w : ι → W) (ℓ : W), Ind2 F w ℓ →
      ∑ u : ι → W, (if ∀ i, u i - w i ∈ Submodule.span F {ℓ} then z u else 0) = 0)
    (b ℓ : W)
    (hind : ∀ (c : {i // i ≠ i₀} → F) (α β : F),
      ∑ i, c i • C i + α • b + β • ℓ = 0 → (∀ i, c i = 0) ∧ α = 0 ∧ β = 0) :
    Ssum i₀ x C (Submodule.span F {b, ℓ}) z b = 0 := by
  set P := Submodule.span F {b, ℓ} with hPdef
  have hbP : b ∈ P := Submodule.subset_span (by simp)
  have hℓP : ℓ ∈ P := Submodule.subset_span (by simp)
  have LS1 : ∀ s : F, ∑ t : F, Ssum i₀ x C P z (b + t • (ℓ + s • b)) = 0 := by
    intro s
    refine line_sum i₀ x hx C P z hH b (ℓ + s • b) (P.add_mem hℓP (P.smul_mem _ hbP)) ?_ ?_
    · intro v hv
      obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hv
      exact ⟨α - β * s, β, by module⟩
    · intro c α β h
      have h' : ∑ i, c i • C i + (α + β * s) • b + β • ℓ = 0 := by
        rw [← h]; module
      obtain ⟨h1, h2, h3⟩ := hind c _ _ h'
      refine ⟨h1, ?_, h3⟩
      simpa [h3] using h2
  have LS2 : ∀ t : F, t ≠ 0 → ∑ v : F, Ssum i₀ x C P z (t • ℓ + v • b) = 0 := by
    intro t ht
    refine line_sum i₀ x hx C P z hH (t • ℓ) b hbP ?_ ?_
    · intro v hv
      obtain ⟨α, β, rfl⟩ := Submodule.mem_span_pair.1 hv
      refine ⟨β / t, α, ?_⟩
      rw [smul_smul, div_mul_cancel₀ β ht]; abel
    · intro c α β h
      have h' : ∑ i, c i • C i + β • b + (α * t) • ℓ = 0 := by
        rw [← h]; module
      obtain ⟨h1, h2, h3⟩ := hind c _ _ h'
      refine ⟨h1, ?_, h2⟩
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h4
      · exact absurd h4 ht
  have h2 : ∀ t : F, t ≠ 0 → ∑ s : F, Ssum i₀ x C P z (b + t • (ℓ + s • b)) = 0 := by
    intro t ht
    rw [← LS2 t ht]
    refine Fintype.sum_equiv ((Equiv.mulLeft₀ t ht).trans (Equiv.addLeft (1 : F))) _ _
      (fun s => ?_)
    congr 1
    show b + t • (ℓ + s • b) = t • ℓ + (1 + t * s) • b
    module
  have h3 : ∑ t : F, ∑ s : F, Ssum i₀ x C P z (b + t • (ℓ + s • b)) = 0 := by
    rw [Finset.sum_comm]
    exact Finset.sum_eq_zero (fun s _ => LS1 s)
  rw [Fintype.sum_eq_single (0 : F) (fun t ht => h2 t ht)] at h3
  simp only [zero_smul, add_zero] at h3
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at h3
  exact (mul_eq_zero.1 h3).resolve_left (Nat.cast_ne_zero.2 Fintype.card_ne_zero)

omit [Fintype F] in
theorem q1 {W : Type} [AddCommGroup W] [Module F W] (b ℓ v : W) :
    (Submodule.span F {b}).mkQ v ∈ Submodule.span F {(Submodule.span F {b}).mkQ ℓ} ↔
      v ∈ Submodule.span F {b, ℓ} := by
  rw [Submodule.mem_span_singleton, Submodule.mem_span_pair]
  constructor
  · rintro ⟨a, ha⟩
    rw [← map_smul, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at ha
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.1 ha
    refine ⟨-c, a, ?_⟩
    rw [neg_smul, hc]; abel
  · rintro ⟨c, a, rfl⟩
    refine ⟨a, ?_⟩
    have hb : (Submodule.span F {b}).mkQ b = 0 := by
      rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
      exact Submodule.mem_span_singleton_self b
    rw [map_add, map_smul, map_smul, hb, smul_zero, zero_add]

open Classical in
/-- Sums over the tuples `u ≡ w` modulo `b = ∑ x i • w i` with `∑ x i • u i = b` vanish. -/
theorem claim2 {n : ℕ}
    (ih : ∀ (ι : Type) [Fintype ι] [DecidableEq ι] (W : Type) [AddCommGroup W] [Module F W]
      [Fintype W] (z : (ι → W) → ℂ),
      Fintype.card ι = n → n + 1 ≤ Module.finrank F W →
      (∀ (w : ι → W) (ℓ : W),
        (∀ (c : ι → F) (γ : F), ∑ i, c i • w i + γ • ℓ = 0 → (∀ i, c i = 0) ∧ γ = 0) →
        ∑ u : ι → W, (if ∀ i, u i - w i ∈ Submodule.span F {ℓ} then z u else 0) = 0) →
      ∀ w : ι → W, LinearIndependent F w → z w = 0)
    {ι W : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module F W] [Fintype W]
    (hcard : Fintype.card ι = n + 1) (hdim : n + 2 ≤ Module.finrank F W)
    (z : (ι → W) → ℂ)
    (hH : ∀ (w : ι → W) (ℓ : W), Ind2 F w ℓ →
      ∑ u : ι → W, (if ∀ i, u i - w i ∈ Submodule.span F {ℓ} then z u else 0) = 0)
    (w : ι → W) (hw : LinearIndependent F w) (x : ι → F) (hx : x ≠ 0) :
    ∑ u : ι → W, (if (∑ i, x i • u i = ∑ i, x i • w i ∧
      ∀ i, u i - w i ∈ Submodule.span F {∑ i, x i • w i}) then z u else 0) = 0 := by
  obtain ⟨i₀, hi₀⟩ : ∃ i₀, x i₀ ≠ 0 := by
    by_contra h
    exact hx (funext (fun i => by
      by_contra hi
      exact h ⟨i, hi⟩))
  have hbdef : ∑ i, x i • w i = x i₀ • w i₀ + ∑ i : {i // i ≠ i₀}, x i • w i :=
    Fintype.sum_eq_add_sum_subtype_ne _ i₀
  generalize hbb : ∑ i, x i • w i = b at hbdef ⊢
  have hb : b ≠ 0 := by
    intro h0
    rw [h0] at hbb
    exact hi₀ (Fintype.linearIndependent_iff.1 hw x hbb i₀)
  let K : Submodule F W := Submodule.span F {b}
  have hKb : K.mkQ b = 0 := by
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact Submodule.mem_span_singleton_self b
  let _ : Fintype (W ⧸ K) := Fintype.ofFinite _
  let y : ({i // i ≠ i₀} → W ⧸ K) → ℂ := fun Cb =>
    ∑ u : ι → W, if (∑ i, x i • u i = b ∧ (fun i : {i // i ≠ i₀} => K.mkQ (u i)) = Cb)
      then z u else 0
  have hcard' : Fintype.card {i // i ≠ i₀} = n := by
    have h1 : Fintype.card {i // i ≠ i₀} = Fintype.card ι - Fintype.card {i // i = i₀} :=
      Fintype.card_subtype_compl (fun i : ι => i = i₀)
    rw [Fintype.card_subtype_eq] at h1
    omega
  have hdim' : n + 1 ≤ Module.finrank F (W ⧸ K) := by
    have h1 := Submodule.finrank_quotient_add_finrank K
    have h2 : Module.finrank F K = 1 := finrank_span_singleton hb
    omega
  have hy : ∀ Cb : {i // i ≠ i₀} → W ⧸ K, LinearIndependent F Cb → y Cb = 0 := by
    refine ih {i // i ≠ i₀} (W ⧸ K) y hcard' hdim' ?_
    intro Cb lb hCl
    choose C hC using fun i => K.mkQ_surjective (Cb i)
    obtain ⟨ℓ, hℓ⟩ := K.mkQ_surjective lb
    have hind : ∀ (c : {i // i ≠ i₀} → F) (α β : F),
        ∑ i, c i • C i + α • b + β • ℓ = 0 → (∀ i, c i = 0) ∧ α = 0 ∧ β = 0 := by
      intro c α β h
      have h' := congrArg K.mkQ h
      rw [map_add, map_add, map_sum, map_smul, map_smul, hKb, smul_zero, add_zero, map_zero,
        hℓ] at h'
      simp only [map_smul, hC] at h'
      obtain ⟨h1, h2⟩ := hCl c β h'
      refine ⟨h1, ?_, h2⟩
      have h3 : α • b = 0 := by
        rw [h2, zero_smul, add_zero] at h
        have h4 : ∑ i, c i • C i = 0 :=
          Finset.sum_eq_zero (fun i _ => by rw [h1 i, zero_smul])
        rwa [h4, zero_add] at h
      rcases smul_eq_zero.1 h3 with h4 | h4
      · exact h4
      · exact absurd h4 hb
    have hpl := planar i₀ x hi₀ C z hH b ℓ hind
    have e1 : (∑ ub : {i // i ≠ i₀} → W ⧸ K,
        if (∀ i, ub i - Cb i ∈ Submodule.span F {lb}) then y ub else 0)
        = ∑ u : ι → W, if (∑ i, x i • u i = b ∧
            ∀ i : {i // i ≠ i₀}, K.mkQ (u i) - Cb i ∈ Submodule.span F {lb})
          then z u else 0 := by
      have h5 := fiber_swap (fun u : ι → W => (fun i : {i // i ≠ i₀} => K.mkQ (u i)))
        (fun ub => ∀ i, ub i - Cb i ∈ Submodule.span F {lb}) (fun u => ∑ i, x i • u i = b) z
      refine Eq.trans ?_ (h5.trans ?_)
      · exact Finset.sum_congr rfl (fun ub _ => if_congr Iff.rfl
          (Finset.sum_congr rfl (fun u _ => if_congr Iff.rfl rfl rfl)) rfl)
      · exact Finset.sum_congr rfl (fun u _ => if_congr Iff.rfl rfl rfl)
    refine Eq.trans (Eq.trans ?_ e1) (Eq.trans ?_ hpl)
    · exact Finset.sum_congr rfl (fun ub _ => if_congr Iff.rfl rfl rfl)
    · unfold Ssum
      refine Finset.sum_congr rfl (fun u _ =>
        if_congr (and_congr Iff.rfl (forall_congr' (fun i => ?_))) rfl rfl)
      rw [← hC i, ← hℓ, ← map_sub]
      exact q1 b ℓ _
  have hli : LinearIndependent F (fun i : {i // i ≠ i₀} => K.mkQ (w i)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have h1 : K.mkQ (∑ i : {i // i ≠ i₀}, c i • w i) = 0 := by
      rw [map_sum]
      simpa only [map_smul] using hc
    rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h1
    let g : ι → F := fun i => if h : i = i₀ then -(a * x i₀) else c ⟨i, h⟩ - a * x i
    have e1 : g i₀ = -(a * x i₀) := dif_pos rfl
    have e2 : ∀ i : {i // i ≠ i₀}, g i = c i - a * x i := fun i => dif_neg i.2
    have hg : ∑ i, g i • w i = 0 := by
      rw [Fintype.sum_eq_add_sum_subtype_ne _ i₀, e1]
      simp only [e2]
      rw [hbdef] at ha
      simp only [sub_smul, Finset.sum_sub_distrib, mul_smul, ← Finset.smul_sum]
      linear_combination (norm := module) -ha
    have hall := Fintype.linearIndependent_iff.1 hw g hg
    have ha0 : a = 0 := by
      have h3 := hall i₀
      rw [e1, neg_eq_zero] at h3
      rcases mul_eq_zero.1 h3 with h4 | h4
      · exact h4
      · exact absurd h4 hi₀
    intro i
    have h3 := hall i
    rw [e2 i, ha0, zero_mul, sub_zero] at h3
    exact h3
  refine Eq.trans ?_ (hy _ hli)
  refine Finset.sum_congr rfl (fun u _ => if_congr ?_ rfl rfl)
  constructor
  · rintro ⟨h1, h2⟩
    refine ⟨h1, funext (fun i => ?_)⟩
    rw [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]
    exact h2 i
  · rintro ⟨h1, h2⟩
    refine ⟨h1, ?_⟩
    have h3 : ∀ i : {i // i ≠ i₀}, u i - w i ∈ K := fun i => by
      have h4 := congrFun h2 i
      rwa [Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq] at h4
    intro i
    by_cases hi : i = i₀
    · rw [hi]
      have e : x i₀ • (u i₀ - w i₀) = - ∑ i : {i // i ≠ i₀}, x i • (u i - w i) := by
        have hu := h1
        rw [hbdef, Fintype.sum_eq_add_sum_subtype_ne _ i₀] at hu
        simp only [smul_sub, Finset.sum_sub_distrib]
        linear_combination (norm := module) hu
      have hmem : x i₀ • (u i₀ - w i₀) ∈ K := by
        rw [e]
        exact K.neg_mem (K.sum_mem (fun i _ => K.smul_mem _ (h3 i)))
      have h5 := K.smul_mem (x i₀)⁻¹ hmem
      rwa [smul_smul, inv_mul_cancel₀ hi₀, one_smul] at h5
    · exact h3 ⟨i, hi⟩

open Classical in
/-- All sums over cosets of `ξ ⊗ ℓ` vanish. -/
theorem allcos {ι W : Type} [Fintype ι] [DecidableEq ι] [AddCommGroup W] [Module F W]
    [Fintype W] (z : (ι → W) → ℂ) (hsupp : ∀ u, ¬ LinearIndependent F u → z u = 0)
    (hH : ∀ (w : ι → W) (ℓ : W), Ind2 F w ℓ →
      ∑ u : ι → W, (if ∀ i, u i - w i ∈ Submodule.span F {ℓ} then z u else 0) = 0)
    (h2 : ∀ (w : ι → W), LinearIndependent F w → ∀ x : ι → F, x ≠ 0 →
      ∑ u : ι → W, (if (∑ i, x i • u i = ∑ i, x i • w i ∧
        ∀ i, u i - w i ∈ Submodule.span F {∑ i, x i • w i}) then z u else 0) = 0)
    (w : ι → W) (ℓ : W) (hℓ : ℓ ≠ 0) :
    ∑ ξ : ι → F, z (fun i => w i + ξ i • ℓ) = 0 := by
  rw [par z w hℓ]
  have hsplit : ∀ u : ι → W,
      (if ∀ i, u i - w i ∈ Submodule.span F {ℓ} then z u else 0) =
        (if (∀ i, u i - w i ∈ Submodule.span F {ℓ}) ∧ Ind2 F u ℓ then z u else 0) +
        ∑ x : ι → F, (if (∀ i, u i - w i ∈ Submodule.span F {ℓ}) ∧ ∑ i, x i • u i = ℓ
          then z u else 0) := by
    intro u
    by_cases hcos : ∀ i, u i - w i ∈ Submodule.span F {ℓ}
    swap
    · rw [if_neg hcos, if_neg (fun h => hcos h.1), zero_add]
      exact (Finset.sum_eq_zero (fun x _ => if_neg (fun h => hcos h.1))).symm
    by_cases hu : LinearIndependent F u
    swap
    · simp [hsupp u hu]
    by_cases hx : ∃ x : ι → F, ∑ i, x i • u i = ℓ
    · obtain ⟨x₀, hx₀⟩ := hx
      have hnot : ¬ Ind2 F u ℓ := by
        intro h
        have h1 := (h x₀ (-1) (by rw [hx₀, neg_smul, one_smul, add_neg_cancel])).2
        exact one_ne_zero (neg_eq_zero.1 h1)
      rw [if_pos hcos, if_neg (fun h => hnot h.2), zero_add, Finset.sum_eq_single x₀]
      · rw [if_pos ⟨hcos, hx₀⟩]
      · intro x _ hne
        rw [if_neg]
        rintro ⟨_, hx⟩
        apply hne
        have h0 : ∑ i, (x i - x₀ i) • u i = 0 := by
          simp only [sub_smul, Finset.sum_sub_distrib, hx, hx₀, sub_self]
        funext i
        exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hu _ h0 i)
      · intro h; exact absurd (Finset.mem_univ _) h
    · have hI : Ind2 F u ℓ := by
        intro c γ h
        have hγ : γ = 0 := by
          by_contra hγ
          apply hx
          refine ⟨fun i => -(γ⁻¹ * c i), ?_⟩
          have h1 : ∑ i, c i • u i = -(γ • ℓ) := eq_neg_of_add_eq_zero_left h
          have e : ∑ i, (-(γ⁻¹ * c i)) • u i = (-γ⁻¹) • ∑ i, c i • u i := by
            rw [Finset.smul_sum]
            exact Finset.sum_congr rfl (fun i _ => by rw [smul_smul, neg_mul])
          rw [e, h1, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hγ, one_smul]
        refine ⟨?_, hγ⟩
        rw [hγ, zero_smul, add_zero] at h
        exact Fintype.linearIndependent_iff.1 hu c h
      rw [if_pos hcos, if_pos ⟨hcos, hI⟩, Finset.sum_eq_zero, add_zero]
      intro x _
      rw [if_neg]
      rintro ⟨_, hx'⟩
      exact hx ⟨x, hx'⟩
  rw [Finset.sum_congr rfl (fun u _ => hsplit u), Finset.sum_add_distrib]
  have hfirst : ∑ u : ι → W,
      (if (∀ i, u i - w i ∈ Submodule.span F {ℓ}) ∧ Ind2 F u ℓ then z u else 0) = 0 := by
    refine avgA (F := F) (fun u => (∀ i, u i - w i ∈ Submodule.span F {ℓ}) ∧ Ind2 F u ℓ) z ℓ
      ?_ ?_
    · rintro u ξ ⟨hc, hI⟩
      have hmem : ∀ i, (u i + ξ i • ℓ) - u i ∈ Submodule.span F {ℓ} := fun i => by
        rw [add_sub_cancel_left]
        exact Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ℓ)
      refine ⟨fun i => ?_, hI.coset hmem⟩
      have h1 : u i + ξ i • ℓ - w i = (u i - w i) + ξ i • ℓ := by abel
      rw [h1]
      exact Submodule.add_mem _ (hc i)
        (Submodule.smul_mem _ _ (Submodule.mem_span_singleton_self ℓ))
    · rintro u ⟨_, hI⟩
      rw [par z u hℓ]
      exact hH u ℓ hI
  have hsecond : ∑ u : ι → W, ∑ x : ι → F,
      (if (∀ i, u i - w i ∈ Submodule.span F {ℓ}) ∧ ∑ i, x i • u i = ℓ then z u else 0) = 0 := by
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero (fun x _ => ?_)
    by_cases hex : ∃ u₀ : ι → W, ((∀ i, u₀ i - w i ∈ Submodule.span F {ℓ}) ∧
        ∑ i, x i • u₀ i = ℓ) ∧ LinearIndependent F u₀
    · obtain ⟨u₀, ⟨hc₀, hx₀⟩, hli₀⟩ := hex
      have hxne : x ≠ 0 := by
        rintro rfl
        apply hℓ
        rw [← hx₀]
        simp
      have h3 := h2 u₀ hli₀ x hxne
      rw [hx₀] at h3
      refine Eq.trans ?_ h3
      refine Finset.sum_congr rfl (fun u _ => if_congr ?_ rfl rfl)
      constructor
      · rintro ⟨hc, hx⟩
        refine ⟨hx, fun i => ?_⟩
        have h4 : u i - u₀ i = (u i - w i) - (u₀ i - w i) := by abel
        rw [h4]
        exact Submodule.sub_mem _ (hc i) (hc₀ i)
      · rintro ⟨hx, hc⟩
        refine ⟨fun i => ?_, hx⟩
        have h4 : u i - w i = (u i - u₀ i) + (u₀ i - w i) := by abel
        rw [h4]
        exact Submodule.add_mem _ (hc i) (hc₀ i)
    · refine Finset.sum_eq_zero (fun u _ => ?_)
      by_cases hcu : (∀ i, u i - w i ∈ Submodule.span F {ℓ}) ∧ ∑ i, x i • u i = ℓ
      · rw [if_pos hcu]
        exact hsupp u (fun hli => hex ⟨u, hcu, hli⟩)
      · rw [if_neg hcu]
  rw [hfirst, hsecond, add_zero]

open Classical in
/-- Lemma G. -/
theorem lemG {F : Type} [Field F] [Fintype F] :
    ∀ (n : ℕ) (ι : Type) [Fintype ι] [DecidableEq ι] (W : Type) [AddCommGroup W] [Module F W]
      [Fintype W] (z : (ι → W) → ℂ),
      Fintype.card ι = n → n + 1 ≤ Module.finrank F W →
      (∀ (w : ι → W) (ℓ : W),
        (∀ (c : ι → F) (γ : F), ∑ i, c i • w i + γ • ℓ = 0 → (∀ i, c i = 0) ∧ γ = 0) →
        ∑ u : ι → W, (if ∀ i, u i - w i ∈ Submodule.span F {ℓ} then z u else 0) = 0) →
      ∀ w : ι → W, LinearIndependent F w → z w = 0 := by
  intro n
  induction n with
  | zero =>
    intro ι _ _ W _ _ _ z hcard hdim hH w _
    have : IsEmpty ι := Fintype.card_eq_zero_iff.1 hcard
    obtain ⟨ℓ, hℓ⟩ := Module.finrank_pos_iff_exists_ne_zero.1
      (by omega : 0 < Module.finrank F W)
    have h := hH w ℓ (fun c γ h => ⟨fun i => isEmptyElim i, by
      rw [Finset.univ_eq_empty, Finset.sum_empty, zero_add] at h
      rcases smul_eq_zero.1 h with h1 | h1
      · exact h1
      · exact absurd h1 hℓ⟩)
    rw [Fintype.sum_unique, if_pos (fun i => isEmptyElim i)] at h
    rwa [Subsingleton.elim w default]
  | succ n ih =>
    intro ι _ _ W _ _ _ z hcard hdim hH w hw
    let z0 : (ι → W) → ℂ := fun u => if LinearIndependent F u then z u else 0
    have hH0 : ∀ (w : ι → W) (ℓ : W), Ind2 F w ℓ →
        ∑ u : ι → W, (if ∀ i, u i - w i ∈ Submodule.span F {ℓ} then z0 u else 0) = 0 := by
      intro w ℓ hI
      refine Eq.trans (Finset.sum_congr rfl (fun u _ => ?_)) (hH w ℓ hI)
      by_cases hc : ∀ i, u i - w i ∈ Submodule.span F {ℓ}
      · rw [if_pos hc, if_pos hc]
        exact if_pos (hI.coset hc).li
      · rw [if_neg hc, if_neg hc]
    have hall := allcos z0 (fun u hu => if_neg hu) hH0
      (fun w hw x hx => claim2 ih hcard (by omega) z0 hH0 w hw x hx)
    have hz0 := fourier z0 (by omega) hall w
    have h1 : z0 w = z w := if_pos hw
    rw [← h1]
    exact hz0

end LemmaG

/-! ### Part 2: reduction of the main statement to Lemma G -/

/-- Congruence for `ite` that does not care which `Decidable` instances are used. -/
theorem ite_congr'' {α : Type} {p q : Prop} (ip : Decidable p) (iq : Decidable q) (h : p ↔ q)
    {x y u v : α} (hx : x = u) (hy : y = v) : @ite α p ip x y = @ite α q iq u v := by
  subst hx hy
  by_cases hp : p
  · rw [if_pos hp, if_pos (h.1 hp)]
  · rw [if_neg hp, if_neg (fun hq => hp (h.2 hq))]

/-- Congruence for conditional sums, for arbitrary `Decidable` instances. -/
theorem sum_ite_congr' {A : Type} [Fintype A] {p q : A → Prop} (ip : DecidablePred p)
    (iq : DecidablePred q) (h : ∀ a, p a ↔ q a) (φ : A → ℂ) :
    ∑ a, @ite ℂ (p a) (ip a) (φ a) 0 = ∑ a, @ite ℂ (q a) (iq a) (φ a) 0 :=
  Finset.sum_congr rfl fun a _ => ite_congr'' _ _ (h a) rfl rfl

/-- Summing fibre sums over the base gives the sum over the total space. -/
theorem sum_fiber {A B : Type} [Fintype A] [Fintype B] (g : A → B) (P : B → Prop)
    (R : A → B → Prop) (iP : DecidablePred P) (iR : ∀ a b, Decidable (R a b))
    (iPg : ∀ a, Decidable (P (g a))) (hR : ∀ a b, R a b ↔ g a = b) (φ : A → ℂ) :
    ∑ u : B, @ite ℂ (P u) (iP u) (∑ a : A, @ite ℂ (R a u) (iR a u) (φ a) 0) 0
      = ∑ a : A, @ite ℂ (P (g a)) (iPg a) (φ a) 0 := by
  have h1 : ∀ u : B, @ite ℂ (P u) (iP u) (∑ a : A, @ite ℂ (R a u) (iR a u) (φ a) 0) 0
      = ∑ a : A, @ite ℂ (P u) (iP u) (@ite ℂ (R a u) (iR a u) (φ a) 0) 0 := by
    intro u
    by_cases hu : P u
    · rw [if_pos hu]
      exact Finset.sum_congr rfl fun a _ => (if_pos hu).symm
    · rw [if_neg hu]
      exact (Finset.sum_eq_zero fun a _ => if_neg hu).symm
  rw [Finset.sum_congr rfl fun u _ => h1 u, Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Fintype.sum_eq_single (g a)]
  · have hRa : R a (g a) := (hR a (g a)).2 rfl
    by_cases hP : P (g a)
    · rw [if_pos hP, if_pos hRa, if_pos hP]
    · rw [if_neg hP, if_neg hP]
  · intro u hu
    have hRu : ¬ R a u := fun h => hu ((hR a u).1 h).symm
    rw [if_neg hRu, ite_self]

open Classical in
/-- The tower: fibre sums over quotients of dimension `card ι + k` vanish. -/
theorem towerP {F : Type} [Field F] [Fintype F] {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Type} [AddCommGroup V] [Module F V] [Fintype V] (φ : (ι → V) → ℂ)
    (hbase : ∀ π : V →ₗ[F] (ι → F), Function.Surjective π →
      ∑ w : ι → V, (if ∀ i, π (w i) = Pi.single i 1 then φ w else 0) = 0) :
    ∀ (k : ℕ) (U : Type) [AddCommGroup U] [Module F U] [Fintype U] (π : V →ₗ[F] U),
      Function.Surjective π → Module.finrank F U = Fintype.card ι + k →
      ∀ u : ι → U, LinearIndependent F u →
      ∑ w : ι → V, (if ∀ i, π (w i) = u i then φ w else 0) = 0 := by
  intro k
  induction k with
  | zero =>
    intro U _ _ _ π hπ hfin u hu
    have hsp : Submodule.span F (Set.range u) = ⊤ :=
      hu.span_eq_top_of_card_eq_finrank' (by omega)
    obtain ⟨b, hbu⟩ : ∃ b : Module.Basis ι F U, ∀ i, b i = u i :=
      ⟨Module.Basis.mk hu hsp.ge, fun i => Module.Basis.mk_apply hu hsp.ge i⟩
    have hb : ∀ i, b.equivFun (u i) = Pi.single i 1 := by
      intro i
      funext j
      have h1 := Module.Basis.equivFun_self b i j
      rw [hbu i] at h1
      rw [h1, Pi.single_apply]
      by_cases h : i = j
      · rw [if_pos h, if_pos h.symm]
      · rw [if_neg h, if_neg (fun h' => h h'.symm)]
    have h0 := hbase (b.equivFun.toLinearMap ∘ₗ π) (b.equivFun.surjective.comp hπ)
    refine (sum_ite_congr' _ _ (fun w => ?_) φ).trans h0
    refine forall_congr' fun i => ?_
    show π (w i) = u i ↔ b.equivFun (π (w i)) = Pi.single i 1
    rw [← hb i]
    exact b.equivFun.injective.eq_iff.symm
  | succ k ih =>
    intro U _ _ _ π hπ hfin u hu
    refine lemG (F := F) (Fintype.card ι) ι U
      (fun u' => ∑ w : ι → V, (if ∀ i, π (w i) = u' i then φ w else 0)) rfl (by omega) ?_ u hu
    intro u₀ ℓ hind
    have hℓ : ℓ ≠ 0 := by
      intro h0
      have h1 := (hind 0 1 (by simp [h0])).2
      exact one_ne_zero h1
    set S : Submodule F U := Submodule.span F {ℓ} with hS
    let _ : Fintype (U ⧸ S) := Fintype.ofFinite _
    have hπ' : Function.Surjective (S.mkQ ∘ₗ π) := (Submodule.mkQ_surjective S).comp hπ
    have hfin' : Module.finrank F (U ⧸ S) = Fintype.card ι + k := by
      have h1 := Submodule.finrank_quotient_add_finrank S
      have h2 : Module.finrank F S = 1 := finrank_span_singleton hℓ
      omega
    have hu' : LinearIndependent F (fun i => S.mkQ (u₀ i)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have h1 : S.mkQ (∑ i, c i • u₀ i) = 0 := by
        rw [map_sum]
        simpa using hc
      have h2 : ∑ i, c i • u₀ i ∈ S := by
        rwa [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero] at h1
      obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.1 h2
      exact (hind c (-a) (by rw [neg_smul, ha, add_neg_cancel])).1
    have h3 := ih (U ⧸ S) (S.mkQ ∘ₗ π) hπ' hfin' (fun i => S.mkQ (u₀ i)) hu'
    refine (sum_fiber (fun (w : ι → V) => fun i => π (w i))
      (fun u'' : ι → U => ∀ i, u'' i - u₀ i ∈ S) (fun w u'' => ∀ i, π (w i) = u'' i) _ _
      (fun _ => Classical.propDecidable _)
      (fun w u'' => ⟨fun h => funext h, fun h i => by rw [← h]⟩) φ).trans ?_
    refine (sum_ite_congr' _ _ (fun w => ?_) φ).trans h3
    refine forall_congr' fun i => ?_
    rw [LinearMap.comp_apply, Submodule.mkQ_apply, Submodule.mkQ_apply, Submodule.Quotient.eq]

open Classical in
/-- The tower lemma: if all fibre sums of `φ` over coordinate surjections `V → F^ι` vanish,
then `φ` vanishes at every linearly independent tuple. -/
theorem tower {F : Type} [Field F] [Fintype F] {ι : Type} [Fintype ι] [DecidableEq ι]
    {V : Type} [AddCommGroup V] [Module F V] [Fintype V] (φ : (ι → V) → ℂ)
    (hbase : ∀ π : V →ₗ[F] (ι → F), Function.Surjective π →
      ∑ w : ι → V, (if ∀ i, π (w i) = Pi.single i 1 then φ w else 0) = 0) :
    ∀ w : ι → V, LinearIndependent F w → φ w = 0 := by
  intro w hw
  have hle : Fintype.card ι ≤ Module.finrank F V := hw.fintype_card_le_finrank
  have h := towerP φ hbase (Module.finrank F V - Fintype.card ι) V LinearMap.id
    Function.surjective_id (by omega) w hw
  rw [Fintype.sum_eq_single w] at h
  · have hc : ∀ i, (LinearMap.id : V →ₗ[F] V) (w i) = w i := fun i => rfl
    rwa [if_pos hc] at h
  · intro w' hw'
    rw [if_neg]
    intro h'
    exact hw' (funext fun i => by simpa using h' i)

/-- A matrix with linearly independent rows is the top block of an invertible matrix. -/
theorem row_completion {F : Type} [Field F] {n r : ℕ} (hr : r ≤ n) (P : Matrix (Fin r) (Fin n) F)
    (hP : LinearIndependent F (fun i => P i)) :
    ∃ M : Matrix (Fin n) (Fin n) F, IsUnit M ∧ ∀ i j, M (Fin.castLE hr i) j = P i j := by
  have key : ∀ k (hk : r ≤ k), k ≤ n → ∃ Q : Fin k → (Fin n → F), LinearIndependent F Q ∧
      ∀ i : Fin r, Q (Fin.castLE hk i) = P i := by
    intro k hk
    induction k, hk using Nat.le_induction with
    | base =>
      intro _
      exact ⟨fun i => P i, hP, fun i => rfl⟩
    | succ k hk ih =>
      intro hkn
      obtain ⟨Q, hQ, hQP⟩ := ih (by omega)
      obtain ⟨x, hx⟩ := exists_linearIndependent_snoc_of_lt_finrank hQ
        (by rw [Module.finrank_fin_fun]; omega)
      refine ⟨Fin.snoc Q x, hx, fun i => ?_⟩
      have h1 : Fin.castLE (Nat.le_succ_of_le hk) i = Fin.castSucc (Fin.castLE hk i) := rfl
      rw [h1, Fin.snoc_castSucc]
      exact hQP i
  obtain ⟨Q, hQ, hQP⟩ := key n hr le_rfl
  refine ⟨Matrix.of Q, ?_, fun i j => ?_⟩
  · exact Matrix.linearIndependent_rows_iff_isUnit.1 hQ
  · exact congrFun (hQP i) j

/-- The matrix of a surjective linear map `F^n → F^r` has linearly independent rows. -/
theorem rows_indep {F : Type} [Field F] {n r : ℕ} (π : (Fin n → F) →ₗ[F] (Fin r → F))
    (hπ : Function.Surjective π) :
    LinearIndependent F (fun i => LinearMap.toMatrix' π i) := by
  rw [Fintype.linearIndependent_iff]
  intro c hc i₀
  obtain ⟨v, hv⟩ := hπ (Pi.single i₀ 1)
  have hπv : ∀ i, (π v) i = ∑ j, LinearMap.toMatrix' π i j * v j := by
    intro i
    rw [← LinearMap.toMatrix'_mulVec π v]
    rfl
  have hcj : ∀ j, ∑ i, c i * LinearMap.toMatrix' π i j = 0 := by
    intro j
    have h1 := congrFun hc j
    simpa using h1
  have h1 : ∑ i, c i * (π v) i = 0 := by
    simp_rw [hπv, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun j _ => ?_
    simp_rw [← mul_assoc]
    rw [← Finset.sum_mul, hcj j, zero_mul]
  rw [hv] at h1
  simpa [Pi.single_apply] using h1

open OMA.S_mo_201516 in
/-- `actMat g⁻¹` undoes `actMat g`. -/
theorem actMat_inv_actMat {F : Type} [Field F] {n r : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) (A : FullRankMat F n r) :
    actMat g⁻¹ (actMat g A) = A := by
  apply Subtype.ext
  show (↑g⁻¹ : Matrix (Fin n) (Fin n) F) * ((g : Matrix (Fin n) (Fin n) F) * A.1) = A.1
  rw [← Matrix.mul_assoc, Units.inv_mul, Matrix.one_mul]

open OMA.S_mo_201516 in
/-- `actMat g` undoes `actMat g⁻¹`. -/
theorem actMat_actMat_inv {F : Type} [Field F] {n r : ℕ}
    (g : Matrix.GeneralLinearGroup (Fin n) F) (A : FullRankMat F n r) :
    actMat g (actMat g⁻¹ A) = A := by
  apply Subtype.ext
  show (g : Matrix (Fin n) (Fin n) F) * ((↑g⁻¹ : Matrix (Fin n) (Fin n) F) * A.1) = A.1
  rw [← Matrix.mul_assoc, Units.mul_inv, Matrix.one_mul]

open OMA.S_mo_201516 in
/-- The value of `mapT`, with whatever instances its definition picked. -/
theorem mapT_apply {F : Type} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ} (hrn : r ≤ n)
    (f' : FullRankMat F n r → ℂ) (h : Matrix.GeneralLinearGroup (Fin r) F) :
    ∃ (instF : Fintype (FullRankMat F n r))
      (inst : ∀ A : FullRankMat F n r,
        Decidable (topRows hrn A.1 = (h : Matrix (Fin r) (Fin r) F))),
      mapT hrn f' h = @Finset.sum (FullRankMat F n r) ℂ _ (@Finset.univ _ instF)
        (fun A => @ite ℂ (topRows hrn A.1 = (h : Matrix (Fin r) (Fin r) F)) (inst A) (f' A) 0) :=
  ⟨_, _, rfl⟩

open OMA.S_mo_201516 in
/-- The top rows of a product, when the top rows of the left factor are `P`. -/
theorem topRows_mul {F : Type} [Field F] {n r : ℕ} (hrn : r ≤ n)
    (M : Matrix (Fin n) (Fin n) F) (P : Matrix (Fin r) (Fin n) F)
    (hMP : ∀ i j, M (Fin.castLE hrn i) j = P i j) (B : Matrix (Fin n) (Fin r) F) :
    topRows hrn (M * B) = P * B := by
  ext i k
  simp only [topRows, Matrix.mul_apply, hMP]

/-- `P * B = 1` column by column. -/
theorem mul_eq_one_iff_cols {F : Type} [Field F] {n r : ℕ} (P : Matrix (Fin r) (Fin n) F)
    (B : Matrix (Fin n) (Fin r) F) :
    P * B = 1 ↔ ∀ k, P.mulVec (fun i => B i k) = Pi.single k 1 := by
  constructor
  · intro h k
    funext i
    have h1 := congrFun (congrFun h i) k
    rw [Matrix.mul_apply, Matrix.one_apply] at h1
    rw [Pi.single_apply]
    exact h1
  · intro h
    ext i k
    have h1 := congrFun (h k) i
    rw [Pi.single_apply] at h1
    rw [Matrix.mul_apply, Matrix.one_apply]
    exact h1

open OMA.S_mo_201516 in
/-- A function all of whose translates lie in the kernel of `mapT` is zero. -/
theorem main_aux {F : Type} [Field F] [Fintype F] [DecidableEq F] {n r : ℕ} (hrn : r ≤ n)
    (f : FullRankMat F n r → ℂ)
    (hf : ∀ g : Matrix.GeneralLinearGroup (Fin n) F, mapT hrn (actVec g f) = 0) : f = 0 := by
  classical
  have hLIcol : ∀ A : FullRankMat F n r, LinearIndependent F (fun k i => A.1 i k) := fun A =>
    Matrix.mulVec_injective_iff.1 A.2
  let f₀ : (Fin r → Fin n → F) → ℂ := fun w =>
    if h : LinearIndependent F w then
      f ⟨Matrix.of (fun i k => w k i), Matrix.mulVec_injective_iff.2 h⟩
    else 0
  have hf₀col : ∀ A : FullRankMat F n r, f₀ (fun k i => A.1 i k) = f A := by
    intro A
    show (if h : LinearIndependent F (fun k i => A.1 i k) then
      f ⟨Matrix.of (fun i k => A.1 i k), Matrix.mulVec_injective_iff.2 h⟩ else 0) = f A
    rw [dif_pos (hLIcol A)]
    rfl
  have hf₀not : ∀ w : Fin r → Fin n → F, ¬ LinearIndependent F w → f₀ w = 0 := by
    intro w hw
    show (if h : LinearIndependent F w then
      f ⟨Matrix.of (fun i k => w k i), Matrix.mulVec_injective_iff.2 h⟩ else 0) = 0
    rw [dif_neg hw]
  have htower := tower (F := F) (ι := Fin r) (V := Fin n → F) f₀ ?_
  · funext A
    have h1 := htower (fun k i => A.1 i k) (hLIcol A)
    rw [hf₀col] at h1
    exact h1
  · intro π hπ
    have hπ' : ∀ v, π v = (LinearMap.toMatrix' π).mulVec v := fun v =>
      (LinearMap.toMatrix'_mulVec π v).symm
    obtain ⟨M, hMu, hMP⟩ := row_completion hrn (LinearMap.toMatrix' π) (rows_indep π hπ)
    obtain ⟨g, hgM⟩ : ∃ g : Matrix.GeneralLinearGroup (Fin n) F,
        (g : Matrix (Fin n) (Fin n) F) = M := ⟨hMu.unit, IsUnit.unit_spec hMu⟩
    obtain ⟨instF, inst, hmap⟩ := mapT_apply hrn (actVec g f) 1
    refine Eq.trans ?_ (hmap.symm.trans (congrFun (hf g) 1))
    symm
    refine Finset.sum_of_injOn (fun A => fun k i => (actMat g⁻¹ A).1 i k) ?_ ?_ ?_ ?_
    · intro A₁ _ A₂ _ h
      have h2 : actMat g⁻¹ A₁ = actMat g⁻¹ A₂ := by
        apply Subtype.ext
        ext i k
        exact congrFun (congrFun h k) i
      have h3 := congrArg (actMat g) h2
      rwa [actMat_actMat_inv, actMat_actMat_inv] at h3
    · intro A _
      exact Finset.mem_coe.2 (Finset.mem_univ _)
    · intro w _ hw
      have hnLI : ¬ LinearIndependent F w := by
        intro hLI
        apply hw
        refine ⟨actMat g ⟨Matrix.of (fun i k => w k i), Matrix.mulVec_injective_iff.2 hLI⟩,
          Finset.mem_coe.2 (@Finset.mem_univ _ instF _), ?_⟩
        show (fun k i => (actMat g⁻¹ (actMat g ⟨Matrix.of (fun i k => w k i),
          Matrix.mulVec_injective_iff.2 hLI⟩)).1 i k) = w
        rw [actMat_inv_actMat]
        rfl
      rw [hf₀not w hnLI, ite_self]
    · intro A _
      refine ite_congr'' _ _ ?_ (hf₀col (actMat g⁻¹ A)).symm rfl
      have hA : A.1 = M * (actMat g⁻¹ A).1 := by
        have h1 := congrArg Subtype.val (actMat_actMat_inv g A)
        rw [← hgM]
        exact h1.symm
      rw [Units.val_one]
      conv_lhs => rw [hA]
      rw [topRows_mul hrn M (LinearMap.toMatrix' π) hMP, mul_eq_one_iff_cols]
      refine forall_congr' fun k => ?_
      rw [hπ']

end OMA.P201516

theorem OMA.solution : type_of% @OMA.S_mo_201516.main := by
  intro F _ _ _ n r _hr1 hrn W hinv hker
  rw [Submodule.eq_bot_iff]
  intro f hf
  exact OMA.P201516.main_aux hrn f (fun g => LinearMap.mem_ker.1 (hker (hinv g f hf)))
