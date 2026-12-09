import OMAStatements.S_mo_466121
import Mathlib

/-!
Proof of mo-466121 (Gromov's compactness of marked groups with k generators).

Route: the indicator functions of the kernels of FreeGroup (Fin k) → Γ i form a sequence in the
compact metrizable space FreeGroup (Fin k) → Bool, so a subsequence converges pointwise. The limit
kernel N is a normal subgroup, and Δ = FreeGroup (Fin k) / N with the images of the free generators
is the limit: for each radius, eventually all words of length at most twice the radius are
relators of Γ (φ j) exactly when they lie in N, and sending each element of Δ to the image of one
of its shortest words gives the required bijections of balls.
-/

namespace OMA466121

open Filter Topology

theorem wordNorm_le {G : Type} [Group G] {k : ℕ} (s : Fin k → G) (w : FreeGroup (Fin k)) :
    OMA.S_mo_466121.wordNorm s (FreeGroup.lift s w) ≤ w.norm :=
  Nat.sInf_le ⟨w, rfl, rfl⟩

theorem exists_word {G : Type} [Group G] {k : ℕ} (s : Fin k → G)
    (hs : Subgroup.closure (Set.range s) = ⊤) (g : G) :
    ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g ∧
      w.norm = OMA.S_mo_466121.wordNorm s g := by
  have hne : {n | ∃ w : FreeGroup (Fin k), FreeGroup.lift s w = g ∧ w.norm = n}.Nonempty := by
    have : g ∈ (FreeGroup.lift s).range := by
      rw [FreeGroup.range_lift_eq_closure, hs]; trivial
    obtain ⟨w, hw⟩ := this
    exact ⟨w.norm, w, hw, rfl⟩
  obtain ⟨w, h1, h2⟩ := Nat.sInf_mem hne
  exact ⟨w, h1, h2⟩

theorem finite_norm_le (k L : ℕ) : {w : FreeGroup (Fin k) | w.norm ≤ L}.Finite := by
  have : {l : List (Fin k × Bool) | l.length ≤ L}.Finite := List.finite_length_le _ _
  exact this.preimage FreeGroup.toWord_injective.injOn

theorem lift_t {k : ℕ} (N : Subgroup (FreeGroup (Fin k))) [N.Normal] (w : FreeGroup (Fin k)) :
    FreeGroup.lift (fun i => (QuotientGroup.mk (FreeGroup.of i) : FreeGroup (Fin k) ⧸ N)) w =
      (QuotientGroup.mk w : FreeGroup (Fin k) ⧸ N) := by
  have : FreeGroup.lift (fun i => (QuotientGroup.mk (FreeGroup.of i) : FreeGroup (Fin k) ⧸ N)) =
      QuotientGroup.mk' N := FreeGroup.ext_hom _ _ (fun i => by simp)
  rw [this]; rfl

instance countable_freeGroup (k : ℕ) : Countable (FreeGroup (Fin k)) :=
  FreeGroup.toWord_injective.countable

theorem subseq_exists {k : ℕ} (Γ : ℕ → Type) [∀ i, Group (Γ i)] (s : ∀ i, Fin k → Γ i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ w : FreeGroup (Fin k),
      (∀ᶠ j in atTop, FreeGroup.lift (s (φ j)) w = 1) ∨
        (∀ᶠ j in atTop, FreeGroup.lift (s (φ j)) w ≠ 1) := by
  classical
  let x : ℕ → (FreeGroup (Fin k) → Bool) := fun i w => decide (FreeGroup.lift (s i) w = 1)
  obtain ⟨a, φ, hφ, hlim⟩ := CompactSpace.tendsto_subseq x
  refine ⟨φ, hφ, fun w => ?_⟩
  have h : Tendsto (fun j => x (φ j) w) atTop (𝓝 (a w)) :=
    ((continuous_apply w).tendsto a).comp hlim
  rw [nhds_discrete, tendsto_pure] at h
  cases hw : a w
  · right
    exact h.mono fun j hj => by simpa [x, hw] using hj
  · left
    exact h.mono fun j hj => by simpa [x, hw] using hj

def Nsub {k : ℕ} (Γ : ℕ → Type) [∀ i, Group (Γ i)] (s : ∀ i, Fin k → Γ i) (φ : ℕ → ℕ) :
    Subgroup (FreeGroup (Fin k)) where
  carrier := {w | ∀ᶠ j in atTop, FreeGroup.lift (s (φ j)) w = 1}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb
    exact (Filter.Eventually.and ha hb).mono fun j h => by simp [h.1, h.2]
  inv_mem' := by
    intro a ha
    exact Filter.Eventually.mono ha fun j h => by simp [h]

theorem Nsub_normal {k : ℕ} (Γ : ℕ → Type) [∀ i, Group (Γ i)] (s : ∀ i, Fin k → Γ i)
    (φ : ℕ → ℕ) : (Nsub Γ s φ).Normal :=
  ⟨fun n hn g => by
    have hn' : ∀ᶠ j in atTop, FreeGroup.lift (s (φ j)) n = 1 := hn
    show ∀ᶠ j in atTop, FreeGroup.lift (s (φ j)) (g * n * g⁻¹) = 1
    exact hn'.mono fun j h => by simp [h]⟩

theorem step {Γ' : Type} [Group Γ'] {k : ℕ} (s' : Fin k → Γ')
    (hs' : Subgroup.closure (Set.range s') = ⊤)
    (N : Subgroup (FreeGroup (Fin k))) [N.Normal] (R : ℕ)
    (hgood : ∀ w : FreeGroup (Fin k), w.norm ≤ 2 * R → (FreeGroup.lift s' w = 1 ↔ w ∈ N)) :
    ∃ f : FreeGroup (Fin k) ⧸ N → Γ',
      Set.BijOn f
        (OMA.S_mo_466121.ball
          (fun i => (QuotientGroup.mk (FreeGroup.of i) : FreeGroup (Fin k) ⧸ N)) R)
        (OMA.S_mo_466121.ball s' R) ∧
      ∀ δ₁ δ₂ : FreeGroup (Fin k) ⧸ N,
        OMA.S_mo_466121.wordNorm
            (fun i => (QuotientGroup.mk (FreeGroup.of i) : FreeGroup (Fin k) ⧸ N)) δ₁ +
          OMA.S_mo_466121.wordNorm
            (fun i => (QuotientGroup.mk (FreeGroup.of i) : FreeGroup (Fin k) ⧸ N)) δ₂ ≤ R →
        f (δ₁ * δ₂⁻¹) = f δ₁ * (f δ₂)⁻¹ := by
  set t : Fin k → FreeGroup (Fin k) ⧸ N :=
    fun i => (QuotientGroup.mk (FreeGroup.of i) : FreeGroup (Fin k) ⧸ N) with ht_def
  have hlt : ∀ w, FreeGroup.lift t w = (QuotientGroup.mk w : FreeGroup (Fin k) ⧸ N) :=
    lift_t N
  have ht : Subgroup.closure (Set.range t) = ⊤ := by
    rw [← FreeGroup.range_lift_eq_closure]
    refine eq_top_iff.2 fun δ _ => ?_
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective δ
    exact ⟨w, hlt w⟩
  have hmk : ∀ u : FreeGroup (Fin k), (QuotientGroup.mk u : FreeGroup (Fin k) ⧸ N) = 1 ↔ u ∈ N :=
    fun u => QuotientGroup.eq_one_iff u
  choose mw hmw1 hmw2 using exists_word t ht
  refine ⟨fun δ => FreeGroup.lift s' (mw δ), ⟨?_, ?_, ?_⟩, ?_⟩
  · intro δ hδ
    change OMA.S_mo_466121.wordNorm t δ ≤ R at hδ
    show OMA.S_mo_466121.wordNorm s' _ ≤ R
    exact (wordNorm_le s' (mw δ)).trans ((hmw2 δ).le.trans hδ)
  · intro δ₁ h₁ δ₂ h₂ he
    change OMA.S_mo_466121.wordNorm t δ₁ ≤ R at h₁
    change OMA.S_mo_466121.wordNorm t δ₂ ≤ R at h₂
    have hn : (mw δ₁ * (mw δ₂)⁻¹).norm ≤ 2 * R := by
      have := FreeGroup.norm_mul_le (mw δ₁) (mw δ₂)⁻¹
      rw [FreeGroup.norm_inv_eq] at this
      have a1 := hmw2 δ₁
      have a2 := hmw2 δ₂
      omega
    have hl : FreeGroup.lift s' (mw δ₁ * (mw δ₂)⁻¹) = 1 := by
      simp only at he
      rw [map_mul, map_inv, he, mul_inv_cancel]
    have hN := (hgood _ hn).1 hl
    have h3 := (hmk _).2 hN
    rw [← hlt, map_mul, map_inv, hmw1, hmw1, mul_inv_eq_one] at h3
    exact h3
  · intro g hg
    change OMA.S_mo_466121.wordNorm s' g ≤ R at hg
    obtain ⟨w, hw1, hw2⟩ := exists_word s' hs' g
    have hδ : OMA.S_mo_466121.wordNorm t (QuotientGroup.mk w) ≤ R := by
      rw [← hlt]
      exact (wordNorm_le t w).trans (hw2 ▸ hg)
    refine ⟨(QuotientGroup.mk w : FreeGroup (Fin k) ⧸ N), hδ, ?_⟩
    have hn : (mw (QuotientGroup.mk w) * w⁻¹).norm ≤ 2 * R := by
      have := FreeGroup.norm_mul_le (mw (QuotientGroup.mk w)) w⁻¹
      rw [FreeGroup.norm_inv_eq] at this
      have a1 := hmw2 (QuotientGroup.mk w)
      omega
    have hu : mw (QuotientGroup.mk w) * w⁻¹ ∈ N := by
      rw [← hmk, ← hlt, map_mul, map_inv, hmw1, hlt, mul_inv_cancel]
    have h3 := (hgood _ hn).2 hu
    rw [map_mul, map_inv, hw1, mul_inv_eq_one] at h3
    exact h3
  · intro δ₁ δ₂ hsum
    have hn12 : (mw δ₁ * (mw δ₂)⁻¹).norm ≤ R := by
      have := FreeGroup.norm_mul_le (mw δ₁) (mw δ₂)⁻¹
      rw [FreeGroup.norm_inv_eq] at this
      have a1 := hmw2 δ₁
      have a2 := hmw2 δ₂
      omega
    have h3n : (mw (δ₁ * δ₂⁻¹)).norm ≤ R := by
      rw [hmw2]
      have := wordNorm_le t (mw δ₁ * (mw δ₂)⁻¹)
      rw [map_mul, map_inv, hmw1, hmw1] at this
      omega
    have hn : ((mw (δ₁ * δ₂⁻¹))⁻¹ * (mw δ₁ * (mw δ₂)⁻¹)).norm ≤ 2 * R := by
      have := FreeGroup.norm_mul_le (mw (δ₁ * δ₂⁻¹))⁻¹ (mw δ₁ * (mw δ₂)⁻¹)
      rw [FreeGroup.norm_inv_eq] at this
      omega
    have hu : (mw (δ₁ * δ₂⁻¹))⁻¹ * (mw δ₁ * (mw δ₂)⁻¹) ∈ N := by
      rw [← hmk, ← hlt, map_mul, map_inv, map_mul, map_inv, hmw1, hmw1, hmw1, inv_mul_cancel]
    have h3 := (hgood _ hn).2 hu
    rw [map_mul, map_inv, map_mul, map_inv, inv_mul_eq_one] at h3
    exact h3

end OMA466121

open Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_466121.main := by
  intro k Γ _ s hs
  obtain ⟨φ, hφ, hdich⟩ := OMA466121.subseq_exists Γ s
  let N : Subgroup (FreeGroup (Fin k)) := OMA466121.Nsub Γ s φ
  have : N.Normal := OMA466121.Nsub_normal Γ s φ
  have hw : ∀ w : FreeGroup (Fin k),
      ∀ᶠ j in atTop, (FreeGroup.lift (s (φ j)) w = 1 ↔ w ∈ N) := by
    intro w
    rcases hdich w with h | h
    · have hN : w ∈ N := h
      exact h.mono fun j hj => by simp [hj, hN]
    · have hN : w ∉ N := by
        intro hN
        have hN' : ∀ᶠ j in atTop, FreeGroup.lift (s (φ j)) w = 1 := hN
        obtain ⟨j, hj1, hj2⟩ := (hN'.and h).exists
        exact hj2 hj1
      exact h.mono fun j hj => by simp [hj, hN]
  have hkey : ∀ L : ℕ, ∀ᶠ j in atTop, ∀ w : FreeGroup (Fin k), w.norm ≤ L →
      (FreeGroup.lift (s (φ j)) w = 1 ↔ w ∈ N) := by
    intro L
    have := (Filter.eventually_all_finite (OMA466121.finite_norm_le k L)).2
      (fun w _ => hw w)
    exact this.mono fun j hj w hwL => hj w hwL
  refine ⟨φ, hφ, FreeGroup (Fin k) ⧸ N, inferInstance,
    fun i => (QuotientGroup.mk (FreeGroup.of i) : FreeGroup (Fin k) ⧸ N), ?_, ?_⟩
  · rw [← FreeGroup.range_lift_eq_closure]
    refine eq_top_iff.2 fun δ _ => ?_
    obtain ⟨w, rfl⟩ := QuotientGroup.mk_surjective δ
    exact ⟨w, OMA466121.lift_t N w⟩
  · classical
    let r : ℕ → ℕ := fun j => Nat.findGreatest (fun R => ∀ w : FreeGroup (Fin k),
      w.norm ≤ 2 * R → (FreeGroup.lift (s (φ j)) w = 1 ↔ w ∈ N)) j
    refine ⟨r, ?_, fun j => OMA466121.step (s (φ j)) (hs (φ j)) N (r j) ?_⟩
    · refine tendsto_atTop.2 fun R => ?_
      exact ((hkey (2 * R)).and (eventually_ge_atTop R)).mono fun j hj =>
        Nat.le_findGreatest hj.2 hj.1
    · refine Nat.findGreatest_spec (P := fun R => ∀ w : FreeGroup (Fin k),
        w.norm ≤ 2 * R → (FreeGroup.lift (s (φ j)) w = 1 ↔ w ∈ N)) (m := 0) (Nat.zero_le j) ?_
      intro w hw0
      have : w = 1 := FreeGroup.norm_eq_zero.1 (by omega)
      subst this
      simp [N.one_mem]
