import OMAStatements.S_mo_329901
import Mathlib

open Matrix CongruenceSubgroup ModularGroup
open scoped MatrixGroups

theorem OMA.stab_329901 {G : Type*} [Fintype G] [DecidableEq G] (f : Finset G → Finset G)
    (R : ℕ → Finset G) (hR : ∀ k, R (k + 1) = f (R k)) (hmono : ∀ X, X ⊆ f X) :
    ∀ n, Fintype.card G ≤ n → f (R n) = R n := by
  intro n hn
  by_contra hne
  have hall : ∀ j ≤ n, f (R j) ≠ R j := by
    intro j hj hfix
    have : ∀ i, R (j + i) = R j := by
      intro i
      induction i with
      | zero => rfl
      | succ i ih => rw [← add_assoc, hR, ih, hfix]
    apply hne
    obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [this i, hfix]
  have hcard : ∀ k ≤ n + 1, k ≤ (R k).card := by
    intro k
    induction k with
    | zero => intro _; exact Nat.zero_le _
    | succ k ih =>
      intro hk
      have h1 := ih (by omega)
      have hss : R k ⊂ R (k + 1) := by
        rw [hR]
        exact Finset.ssubset_iff_subset_ne.mpr ⟨hmono _, fun h => hall k (by omega) h.symm⟩
      have := Finset.card_lt_card hss
      omega
  have h1 := hcard (n + 1) le_rfl
  have h2 := Finset.card_le_univ (R (n + 1))
  omega

theorem OMA.gle_329901 (N M : ℕ) (h : N ∣ M) (g : SL(2, ℤ)) (hg : g ∈ Gamma M) :
    g ∈ Gamma N := by
  have z0 : ∀ z : ℤ, (z : ZMod M) = 0 → (z : ZMod N) = 0 := by
    intro z hz
    rw [ZMod.intCast_zmod_eq_zero_iff_dvd] at hz ⊢
    exact dvd_trans (Int.natCast_dvd_natCast.mpr h) hz
  have z1 : ∀ z : ℤ, (z : ZMod M) = 1 → (z : ZMod N) = 1 := by
    intro z hz
    have : ((z - 1 : ℤ) : ZMod M) = 0 := by push_cast; rw [hz]; ring
    have := z0 _ this
    push_cast at this
    exact sub_eq_zero.mp this
  rw [Gamma_mem] at hg ⊢
  exact ⟨z1 _ hg.1, z0 _ hg.2.1, z0 _ hg.2.2.1, z1 _ hg.2.2.2⟩

theorem OMA.one_mem_329901 : ∀ k, (1 : SL(2, ℤ)) ∈ OMA.S_mo_329901.candidates k := by
  intro k
  induction k with
  | zero => simp [OMA.S_mo_329901.candidates]
  | succ k ih =>
    simp only [OMA.S_mo_329901.candidates]
    exact List.mem_append_left _ (List.mem_append_left _ ih)

theorem OMA.reach_329901 (M : ℕ) (hM : 0 < M) (g : SL(2, ℤ)) :
    ∃ w ∈ OMA.S_mo_329901.candidates (M ^ 4),
      OMA.S_mo_329901.reduce M w = OMA.S_mo_329901.reduce M g := by
  haveI : NeZero M := ⟨hM.ne'⟩
  classical
  set red := OMA.S_mo_329901.reduce M with hred
  let R : ℕ → Finset (SL(2, ZMod M)) := fun k =>
    ((OMA.S_mo_329901.candidates k).map red).toFinset
  let f : Finset (SL(2, ZMod M)) → Finset (SL(2, ZMod M)) := fun X =>
    X ∪ X.image (red S * ·) ∪ X.image (red T * ·)
  have hR : ∀ k, R (k + 1) = f (R k) := by
    intro k
    ext y
    simp only [R, f, OMA.S_mo_329901.candidates, List.map_append, List.map_map,
      List.toFinset_append, Finset.mem_union, Finset.mem_image, List.mem_toFinset,
      List.mem_map, Function.comp_apply, map_mul]
    constructor
    · rintro ((h | ⟨a, ha, rfl⟩) | ⟨a, ha, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨red a, ⟨a, ha, rfl⟩, rfl⟩)
      · exact Or.inr ⟨red a, ⟨a, ha, rfl⟩, rfl⟩
    · rintro ((h | ⟨_, ⟨a, ha, rfl⟩, rfl⟩) | ⟨_, ⟨a, ha, rfl⟩, rfl⟩)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr ⟨a, ha, rfl⟩)
      · exact Or.inr ⟨a, ha, rfl⟩
  have hmono : ∀ X, X ⊆ f X := fun X => by
    intro x hx; simp only [f, Finset.mem_union]; exact Or.inl (Or.inl hx)
  have hcardG : Fintype.card (SL(2, ZMod M)) ≤ M ^ 4 := by
    have h1 := Fintype.card_le_of_injective
      (fun g : SL(2, ZMod M) => (g : Matrix (Fin 2) (Fin 2) (ZMod M))) Subtype.coe_injective
    refine h1.trans (le_of_eq ?_)
    show Fintype.card (Fin 2 → Fin 2 → ZMod M) = M ^ 4
    simp [Fintype.card_fun, ZMod.card, ← pow_mul]
  have hfix := OMA.stab_329901 f R hR hmono (M ^ 4) hcardG
  set X := R (M ^ 4) with hX
  have hS : ∀ x ∈ X, red S * x ∈ X := by
    intro x hx; rw [← hfix]; simp only [f, Finset.mem_union, Finset.mem_image]
    exact Or.inl (Or.inr ⟨x, hx, rfl⟩)
  have hT : ∀ x ∈ X, red T * x ∈ X := by
    intro x hx; rw [← hfix]; simp only [f, Finset.mem_union, Finset.mem_image]
    exact Or.inr ⟨x, hx, rfl⟩
  have hall : ∀ h : SL(2, ℤ), ∀ x ∈ X, red h * x ∈ X := by
    intro h
    have hh : h ∈ Subgroup.closure {S, T} := by
      rw [SpecialLinearGroup.SL2Z_generators]; exact Subgroup.mem_top h
    induction hh using Subgroup.closure_induction with
    | mem y hy =>
      rcases hy with rfl | rfl
      · exact hS
      · exact hT
    | one => intro x hx; simpa using hx
    | mul a b _ _ ha hb =>
      intro x hx; rw [map_mul, mul_assoc]; exact ha _ (hb x hx)
    | inv a _ ha =>
      intro x hx
      have himg : X.image (red a * ·) = X := by
        apply Finset.eq_of_subset_of_card_le
        · intro y hy
          obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hy
          exact ha z hz
        · rw [Finset.card_image_of_injective _ (mul_right_injective _)]
      rw [← himg] at hx
      obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hx
      rw [map_inv, inv_mul_cancel_left]
      exact hz
  have h1 : (1 : SL(2, ZMod M)) ∈ X := by
    simp only [X, R, List.mem_toFinset, List.mem_map]
    exact ⟨1, OMA.one_mem_329901 _, map_one _⟩
  have := hall g 1 h1
  rw [mul_one] at this
  simp only [X, R, List.mem_toFinset, List.mem_map] at this
  exact this

theorem OMA.solution : type_of% @OMA.S_mo_329901.main := by
  intro N M hM hNM
  have hker : ∀ g w : SL(2, ℤ), OMA.S_mo_329901.reduce M g = OMA.S_mo_329901.reduce M w ↔
      g⁻¹ * w ∈ Gamma M := by
    intro g w
    rw [Gamma_mem']
    change _ ↔ OMA.S_mo_329901.reduce M (g⁻¹ * w) = 1
    rw [map_mul, map_inv, inv_mul_eq_one]
  refine ⟨fun g hg => ?_, hker⟩
  obtain ⟨w, hw, hred⟩ := OMA.reach_329901 M hM g
  have h2 : g⁻¹ * w ∈ Gamma M := (hker g w).mp hred.symm
  refine ⟨w, hw, ?_, h2⟩
  have h3 := OMA.gle_329901 N M hNM _ h2
  have : w = g * (g⁻¹ * w) := by group
  rw [this]
  exact (Gamma N).mul_mem hg h3
