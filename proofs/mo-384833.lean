import OMAStatements.S_mo_384833
import Mathlib

namespace OMA.P_mo_384833

open OMA.S_mo_384833 Equiv Finset

private lemma zmod2_units_smul (u : ℤˣ) (a : ZMod 2) : u • a = a := by
  rcases Int.units_eq_one_or u with rfl | rfl
  · simp
  · change (-1 : ℤ) • a = a
    simp only [neg_smul, one_smul]
    fin_cases a <;> rfl

private lemma card_even_perms {n : ℕ} (hn : 2 ≤ n) :
    2 * (Finset.univ.filter (fun σ : Perm (Fin n) => Perm.sign σ = 1)).card = n.factorial := by
  let i0 : Fin n := ⟨0, by omega⟩
  let i1 : Fin n := ⟨1, by omega⟩
  have hne : i0 ≠ i1 := by simp [i0, i1, Fin.ext_iff]
  let sw : Perm (Fin n) := Equiv.swap i0 i1
  have hsw_sign : Perm.sign sw = -1 := Perm.sign_swap hne
  let evenSet := Finset.univ.filter (fun σ : Perm (Fin n) => Perm.sign σ = 1)
  let oddSet := Finset.univ.filter (fun σ : Perm (Fin n) => Perm.sign σ = -1)
  have hdisj : Disjoint evenSet oddSet := by
    rw [Finset.disjoint_left]
    intro σ h1 h2
    simp only [evenSet, oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rw [h1] at h2
    exact absurd (congrArg Units.val h2) (by decide)
  have hunion : evenSet ∪ oddSet = Finset.univ := by
    ext σ
    simp only [evenSet, oddSet, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    exact Int.units_eq_one_or (Perm.sign σ)
  have hbij : evenSet.card = oddSet.card := by
    refine Finset.card_bij (fun σ _ => sw * σ) ?_ ?_ ?_
    · intro σ hσ
      simp only [evenSet, oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hσ ⊢
      rw [map_mul, hsw_sign, hσ, mul_one]
    · intro σ₁ _ σ₂ _ h
      exact mul_left_cancel h
    · intro τ hτ
      refine ⟨sw * τ, ?_, ?_⟩
      · simp only [evenSet, oddSet, Finset.mem_filter, Finset.mem_univ, true_and] at hτ ⊢
        rw [map_mul, hsw_sign, hτ]
        rfl
      · rw [← mul_assoc, Equiv.Perm.mul_def]
        ext k
        simp [sw, Equiv.swap_apply_self]
  have htot : (evenSet ∪ oddSet).card = (Finset.univ : Finset (Perm (Fin n))).card :=
    congrArg Finset.card hunion
  rw [Finset.card_union_of_disjoint hdisj, ← hbij, Finset.card_univ, Fintype.card_perm,
    Fintype.card_fin] at htot
  dsimp only [evenSet] at htot
  omega

private def testMat {n : ℕ} (σ : Perm (Fin n)) (x : Fin n → Bool) : IntMatrix n :=
  fun i j => if i = σ j ∧ x j = true then 1 else 0

private lemma testMat_permanent {n : ℕ} (σ : Perm (Fin n)) (x : Fin n → Bool) :
    (testMat σ x).permanent = ∏ j : Fin n, (if x j = true then (1 : ℤ) else 0) := by
  unfold Matrix.permanent testMat
  refine (Finset.sum_eq_single σ (fun τ _ hτ => ?_) (fun h => (h (Finset.mem_univ σ)).elim)).trans ?_
  · have hex : ∃ j : Fin n, τ j ≠ σ j := by
      by_contra hall
      push_neg at hall
      exact hτ (Equiv.ext hall)
    obtain ⟨j, hj⟩ := hex
    exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg (fun h => hj h.1))
  · simp

private lemma testMat_det {n : ℕ} (σ : Perm (Fin n)) (x : Fin n → Bool) :
    (testMat σ x).det = (Perm.sign σ : ℤ) * ∏ j : Fin n, (if x j = true then (1 : ℤ) else 0) := by
  rw [Matrix.det_apply]
  refine (Finset.sum_eq_single σ (fun τ _ hτ => ?_) (fun h => (h (Finset.mem_univ σ)).elim)).trans ?_
  · have hex : ∃ j : Fin n, τ j ≠ σ j := by
      by_contra hall
      push_neg at hall
      exact hτ (Equiv.ext hall)
    obtain ⟨j, hj⟩ := hex
    have hp : (∏ j : Fin n, testMat σ x (τ j) j) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ j) (if_neg (fun h => hj h.1))
    simp [hp]
  · simp [testMat, Units.smul_def, zsmul_eq_mul]

private lemma testMat_promised {n : ℕ} (σ : Perm (Fin n)) (hσ : Perm.sign σ = 1)
    (x : Fin n → Bool) : Promised (testMat σ x) := by
  refine ⟨fun i j => ?_, ?_, ?_⟩
  · dsimp [testMat]
    split_ifs <;> simp
  · rw [testMat_permanent, testMat_det, hσ]
    simp
  · rw [testMat_det, hσ]
    simp only [Units.val_one, one_mul]
    by_cases hx : ∀ j : Fin n, x j = true
    · right
      exact Finset.prod_eq_one fun j _ => if_pos (hx j)
    · left
      push_neg at hx
      obtain ⟨j, hj⟩ := hx
      exact Finset.prod_eq_zero (Finset.mem_univ j) (if_neg hj)

open Classical in
private lemma gate_eval_testMat {n m : ℕ} (g : Gate n m) (σ : Perm (Fin n)) (x : Fin n → Bool) :
    g.eval (testMat σ x) =
      if Set.range (σ ∘ g.cols) ⊆ Set.range g.rows then
        ∏ c : Fin g.order, (if x (g.cols c) = true then (1 : ZMod 2) else 0)
      else 0 := by
  unfold Gate.eval modTwo
  rw [Matrix.det_apply]
  by_cases hsub : Set.range (σ ∘ g.cols) ⊆ Set.range g.rows
  · rw [if_pos hsub]
    have hex : ∀ c : Fin g.order, ∃ r : Fin g.order, g.rows r = σ (g.cols c) := fun c =>
      hsub ⟨c, rfl⟩
    let f : Fin g.order → Fin g.order := fun c => (hex c).choose
    have hf_spec : ∀ c, g.rows (f c) = σ (g.cols c) := fun c => (hex c).choose_spec
    have hf_inj : Function.Injective f := by
      intro c₁ c₂ h
      have h1 := hf_spec c₁
      have h2 := hf_spec c₂
      rw [h, h2] at h1
      exact (g.cols.injective (σ.injective h1)).symm
    let τ₀ : Perm (Fin g.order) := Equiv.ofBijective f (Finite.injective_iff_bijective.1 hf_inj)
    refine (Finset.sum_eq_single τ₀ (fun τ _ hτ => ?_) (fun h => (h (Finset.mem_univ τ₀)).elim)).trans ?_
    · have hc : ∃ c : Fin g.order, τ c ≠ τ₀ c := by
        by_contra hall
        push_neg at hall
        exact hτ (Equiv.ext hall)
      obtain ⟨c, hc⟩ := hc
      have hrow : g.rows (τ c) ≠ σ (g.cols c) := by
        intro heq
        apply hc
        apply g.rows.injective
        rw [heq]
        exact (hf_spec c).symm
      have hz : ((Matrix.map (testMat σ x) (fun a : ℤ => (a : ZMod 2))).submatrix g.rows g.cols)
          (τ c) c = 0 := by
        simp [Matrix.submatrix_apply, Matrix.map_apply, testMat, hrow]
      have hp : (∏ i : Fin g.order,
          ((Matrix.map (testMat σ x) (fun a : ℤ => (a : ZMod 2))).submatrix g.rows g.cols)
            (τ i) i) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ c) hz
      rw [hp, smul_zero]
    · rw [zmod2_units_smul]
      refine Finset.prod_congr rfl fun c _ => ?_
      have heq : g.rows (τ₀ c) = σ (g.cols c) := hf_spec c
      simp [Matrix.submatrix_apply, Matrix.map_apply, testMat, heq]
  · rw [if_neg hsub]
    have hnot : ∃ c : Fin g.order, ∀ r : Fin g.order, g.rows r ≠ σ (g.cols c) := by
      by_contra hall
      push_neg at hall
      apply hsub
      rintro _ ⟨c, rfl⟩
      exact hall c
    obtain ⟨c₀, hc₀⟩ := hnot
    refine Finset.sum_eq_zero fun τ _ => ?_
    have hz : ((Matrix.map (testMat σ x) (fun a : ℤ => (a : ZMod 2))).submatrix g.rows g.cols)
        (τ c₀) c₀ = 0 := by
      simp [Matrix.submatrix_apply, Matrix.map_apply, testMat, hc₀ (τ c₀)]
    have hp : (∏ i : Fin g.order,
        ((Matrix.map (testMat σ x) (fun a : ℤ => (a : ZMod 2))).submatrix g.rows g.cols)
          (τ i) i) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ c₀) hz
    rw [hp, smul_zero]

private lemma sum_bool_prod (S : Finset (Fin n)) :
    (∑ x : Fin n → Bool, ∏ i ∈ S, (if x i = true then (1 : ZMod 2) else 0)) =
      if S = Finset.univ then 1 else 0 := by
  by_cases hS : S = Finset.univ
  · subst hS
    rw [if_pos rfl]
    refine (Finset.sum_eq_single (fun _ => true) (fun x _ hx => ?_)
      (fun h => (h (Finset.mem_univ _)).elim)).trans ?_
    · have hex : ∃ i : Fin n, x i ≠ true := by
        by_contra hall
        push_neg at hall
        exact hx (funext hall)
      obtain ⟨i, hi⟩ := hex
      exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)
    · simp
  · rw [if_neg hS]
    have hex : ∃ k : Fin n, k ∉ S := by
      by_contra hall
      push_neg at hall
      exact hS (Finset.eq_univ_iff_forall.2 hall)
    obtain ⟨k, hk⟩ := hex
    let flip : (Fin n → Bool) → (Fin n → Bool) := fun x i => if i = k then !x k else x i
    have hflip_inv : ∀ x, flip (flip x) = x := by
      intro x
      ext i
      dsimp [flip]
      by_cases hi : i = k <;> simp [hi]
    have hflip_val : ∀ x,
        (∏ i ∈ S, (if (flip x) i = true then (1 : ZMod 2) else 0)) =
        ∏ i ∈ S, (if x i = true then (1 : ZMod 2) else 0) := by
      intro x
      refine Finset.prod_congr rfl fun i hi => ?_
      have hik : i ≠ k := fun h => hk (h ▸ hi)
      simp [flip, hik]
    have h2 : ∑ x : Fin n → Bool, ∏ i ∈ S, (if x i = true then (1 : ZMod 2) else 0) =
        ∑ x : Fin n → Bool, ∏ i ∈ S, (if (flip x) i = true then (1 : ZMod 2) else 0) :=
      Finset.sum_congr rfl fun x _ => (hflip_val x).symm
    have hbij : (∑ x : Fin n → Bool, ∏ i ∈ S, (if (flip x) i = true then (1 : ZMod 2) else 0)) =
        ∑ x : Fin n → Bool, ∏ i ∈ S, (if x i = true then (1 : ZMod 2) else 0) := by
      refine Finset.sum_bij (fun x _ => flip x) (fun x _ => Finset.mem_univ _)
        (fun x₁ _ x₂ _ h => by have := congrArg flip h; rwa [hflip_inv, hflip_inv] at this)
        (fun y _ => ⟨flip y, Finset.mem_univ _, hflip_inv y⟩) (fun _ _ => rfl)
    -- Use Finset.univ.filter (fun x => x k = true) vs false
    let T0 := Finset.univ.filter (fun x : Fin n → Bool => x k = false)
    let T1 := Finset.univ.filter (fun x : Fin n → Bool => x k = true)
    have hdisj : Disjoint T0 T1 := by
      rw [Finset.disjoint_left]
      intro x hx0 hx1
      simp only [T0, T1, Finset.mem_filter, Finset.mem_univ, true_and] at hx0 hx1
      rw [hx0] at hx1
      cases hx1
    have hunion : T0 ∪ T1 = Finset.univ := by
      ext x
      simp only [T0, T1, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      cases x k <;> simp
    rw [← hunion, Finset.sum_union hdisj]
    have hsum_eq : (∑ x ∈ T1, ∏ i ∈ S, (if x i = true then (1 : ZMod 2) else 0)) =
        ∑ x ∈ T0, ∏ i ∈ S, (if x i = true then (1 : ZMod 2) else 0) := by
      refine Finset.sum_bij (fun x _ => flip x) ?_ ?_ ?_ ?_
      · intro x hx
        simp only [T0, T1, Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
        simp [flip, hx]
      · intro x₁ _ x₂ _ h
        have := congrArg flip h
        rwa [hflip_inv, hflip_inv] at this
      · intro y hy
        refine ⟨flip y, ?_, hflip_inv y⟩
        simp only [T0, T1, Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
        simp [flip, hy]
      · intro x _
        exact (hflip_val x).symm
    rw [hsum_eq, ← two_mul]
    change (2 : ZMod 2) * _ = 0
    rw [show (2 : ZMod 2) = 0 from rfl, zero_mul]

open Classical in
private lemma term_sum_eq {n m : ℕ} (L : List (Gate n m)) (σ : Perm (Fin n)) :
    (∑ x : Fin n → Bool, (L.map (fun g => g.eval (testMat σ x))).prod) =
      if (∀ g ∈ L, Set.range (σ ∘ g.cols) ⊆ Set.range g.rows) ∧
         ((⋃ g ∈ L, Set.range g.cols) = Set.univ) then (1 : ZMod 2) else 0 := by
  by_cases hcond : ∀ g ∈ L, Set.range (σ ∘ g.cols) ⊆ Set.range g.rows
  · have hprod_eq : ∀ x : Fin n → Bool,
        (L.map (fun g => g.eval (testMat σ x))).prod =
        ∏ i ∈ (Finset.univ.filter fun i : Fin n => ∃ g ∈ L, i ∈ Set.range g.cols),
          (if x i = true then (1 : ZMod 2) else 0) := by
      intro x
      have h1 : (L.map (fun g => g.eval (testMat σ x))).prod =
          (L.map (fun g => ∏ c : Fin g.order,
            (if x (g.cols c) = true then (1 : ZMod 2) else 0))).prod := by
        congr 1
        refine List.map_congr_left fun g hg => ?_
        rw [gate_eval_testMat, if_pos (hcond g hg)]
      rw [h1]
      by_cases hall : ∀ i : Fin n, (∃ g ∈ L, i ∈ Set.range g.cols) → x i = true
      · have hL : ∀ g ∈ L, (∏ c : Fin g.order,
            (if x (g.cols c) = true then (1 : ZMod 2) else 0)) = 1 := fun g hg =>
          Finset.prod_eq_one fun c _ => if_pos (hall (g.cols c) ⟨g, hg, c, rfl⟩)
        have hR : ∀ i ∈ Finset.univ.filter (fun i : Fin n => ∃ g ∈ L, i ∈ Set.range g.cols),
            (if x i = true then (1 : ZMod 2) else 0) = 1 := fun i hi =>
          if_pos (hall i (Finset.mem_filter.1 hi).2)
        rw [List.prod_eq_one (by intro a ha; obtain ⟨g, hg, rfl⟩ := List.mem_map.1 ha; exact hL g hg),
          Finset.prod_eq_one hR]
      · push_neg at hall
        obtain ⟨i₀, ⟨g₀, hg₀, c₀, hc₀⟩, hx₀⟩ := hall
        have hzL : (∏ c : Fin g₀.order,
            (if x (g₀.cols c) = true then (1 : ZMod 2) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_univ c₀) (if_neg (by rw [hc₀]; exact hx₀))
        have hzR : (∏ i ∈ Finset.univ.filter (fun i : Fin n => ∃ g ∈ L, i ∈ Set.range g.cols),
            (if x i = true then (1 : ZMod 2) else 0)) = 0 :=
          Finset.prod_eq_zero (Finset.mem_filter.2 ⟨Finset.mem_univ i₀, g₀, hg₀, c₀, hc₀⟩)
            (if_neg hx₀)
        rw [List.prod_eq_zero (List.mem_map.2 ⟨g₀, hg₀, hzL⟩), hzR]
    simp_rw [hprod_eq]
    rw [sum_bool_prod]
    have heqv : (Finset.univ.filter fun i : Fin n => ∃ g ∈ L, i ∈ Set.range g.cols) = Finset.univ ↔
        (⋃ g ∈ L, Set.range g.cols) = Set.univ := by
      rw [Finset.eq_univ_iff_forall, Set.eq_univ_iff_forall]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_iUnion, exists_prop]
    simp only [heqv]
    by_cases hcov : (⋃ g ∈ L, Set.range g.cols) = Set.univ
    · rw [if_pos hcov, if_pos ⟨hcond, hcov⟩]
    · rw [if_neg hcov, if_neg (fun h => hcov h.2)]
  · rw [if_neg (fun h => hcond h.1)]
    have hzero : ∀ x : Fin n → Bool, (L.map (fun g => g.eval (testMat σ x))).prod = 0 := by
      intro x
      push_neg at hcond
      obtain ⟨g, hg, hnot⟩ := hcond
      refine List.prod_eq_zero (List.mem_map.2 ⟨g, hg, ?_⟩)
      rw [gate_eval_testMat, if_neg hnot]
    simp [hzero]

private lemma formula_cover_perm {n m s : ℕ} (F : Formula n m s) (hF : Correct F)
    (σ : Perm (Fin n)) (hσ : Perm.sign σ = 1) :
    ∃ t : Fin s,
      (∀ g ∈ F t, Set.range (σ ∘ g.cols) ⊆ Set.range g.rows) ∧
      (⋃ g ∈ F t, Set.range g.cols) = Set.univ := by
  have hsum_eval : (∑ x : Fin n → Bool, F.eval (testMat σ x)) = 1 := by
    have heq : ∀ x : Fin n → Bool, F.eval (testMat σ x) =
        if ∀ j : Fin n, x j = true then (1 : ZMod 2) else 0 := by
      intro x
      rw [hF (testMat σ x) (testMat_promised σ hσ x), testMat_det, hσ]
      simp only [Units.val_one, one_mul, Int.cast_prod]
      by_cases hx : ∀ j : Fin n, x j = true
      · rw [if_pos hx]
        exact Finset.prod_eq_one fun j _ => by rw [if_pos (hx j)]; rfl
      · rw [if_neg hx]
        push_neg at hx
        obtain ⟨j, hj⟩ := hx
        exact Finset.prod_eq_zero (Finset.mem_univ j) (by rw [if_neg hj]; rfl)
    simp_rw [heq]
    refine (Finset.sum_eq_single (fun _ => true) (fun x _ hx => ?_)
      (fun h => (h (Finset.mem_univ _)).elim)).trans (by simp)
    have hex : ∃ j, x j ≠ true := by
      by_contra hall; push_neg at hall; exact hx (funext hall)
    obtain ⟨j, hj⟩ := hex
    exact if_neg (fun h => hj (h j))
  have hcomm : (∑ x : Fin n → Bool, F.eval (testMat σ x)) =
      ∑ t : Fin s, ∑ x : Fin n → Bool, ((F t).map (fun g => g.eval (testMat σ x))).prod := by
    unfold Formula.eval
    exact Finset.sum_comm
  rw [hsum_eval] at hcomm
  by_contra hnone
  push_neg at hnone
  have hzero : (∑ t : Fin s, ∑ x : Fin n → Bool,
      ((F t).map (fun g => g.eval (testMat σ x))).prod) = 0 := by
    refine Finset.sum_eq_zero fun t _ => ?_
    rw [term_sum_eq]
    rw [if_neg]
    intro h
    exact hnone t h.1 h.2
  rw [hzero] at hcomm
  exact one_ne_zero hcomm

private lemma prod_factorial_le_div_mod {ι : Type*} [Fintype ι] (m n : ℕ) (hm : 1 ≤ m)
    (f : ι → ℕ) (hsum : ∑ s : ι, f s = n) (hle : ∀ s : ι, f s ≤ m) :
    (∏ s : ι, (f s).factorial) ≤ (m.factorial ^ (n / m)) * (n % m).factorial := by
  classical
  have hsum_sq_le : ∀ (g : ι → ℕ), ∑ s : ι, (g s) ^ 2 ≤ (∑ s : ι, g s) ^ 2 := by
    intro g
    have : ∀ (s : Finset ι), ∑ i ∈ s, (g i) ^ 2 ≤ (∑ i ∈ s, g i) ^ 2 := by
      intro s
      induction s using Finset.induction with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
        have : 0 ≤ 2 * g a * ∑ i ∈ s, g i := Nat.zero_le _
        omega
    exact this Finset.univ
  have hbase : ∀ (f : ι → ℕ), ∑ s : ι, f s = n → (∀ s : ι, f s ≤ m) →
      (¬ ∃ s₁ s₂ : ι, s₁ ≠ s₂ ∧ 0 < f s₁ ∧ f s₁ ≤ f s₂ ∧ f s₂ < m) →
      (∏ s : ι, (f s).factorial) ≤ (m.factorial ^ (n / m)) * (n % m).factorial := by
    intro f hsum hle hpair
    have huniq : ∀ s₁ s₂ : ι, s₁ ≠ s₂ → 0 < f s₁ → f s₁ < m → 0 < f s₂ → f s₂ < m → False := by
      intro s₁ s₂ hne hp1 hl1 hp2 hl2
      rcases le_total (f s₁) (f s₂) with h12 | h21
      · exact hpair ⟨s₁, s₂, hne, hp1, h12, hl2⟩
      · exact hpair ⟨s₂, s₁, hne.symm, hp2, h21, hl1⟩
    let Mset := Finset.univ.filter (fun s : ι => f s = m)
    let Rset := Finset.univ.filter (fun s : ι => 0 < f s ∧ f s < m)
    have hRcard : Rset.card ≤ 1 := by
      rw [Finset.card_le_one]
      intro s₁ hs₁ s₂ hs₂
      by_contra hne
      simp only [Rset, Finset.mem_filter, Finset.mem_univ, true_and] at hs₁ hs₂
      exact huniq s₁ s₂ hne hs₁.1 hs₁.2 hs₂.1 hs₂.2
    have hsum_split : n = Mset.card * m + ∑ s ∈ Rset, f s := by
      rw [← hsum]
      have hpart : ∀ s : ι, f s = (if f s = m then m else 0) + (if 0 < f s ∧ f s < m then f s else 0) := by
        intro s
        have h := hle s
        by_cases hm' : f s = m
        · simp [hm']
        · have hlt' : f s < m := lt_of_le_of_ne h hm'
          by_cases hp' : 0 < f s
          · simp [hm', hp', hlt']
          · have hz : f s = 0 := by omega
            simp [hz, hm']
      calc ∑ s : ι, f s
          = ∑ s : ι, ((if f s = m then m else 0) + (if 0 < f s ∧ f s < m then f s else 0)) :=
            Finset.sum_congr rfl fun s _ => hpart s
        _ = (∑ s : ι, if f s = m then m else 0) +
            (∑ s : ι, if 0 < f s ∧ f s < m then f s else 0) := Finset.sum_add_distrib
        _ = Mset.card * m + ∑ s ∈ Rset, f s := by
            rw [← Finset.sum_filter, ← Finset.sum_filter]
            simp [Mset, Rset, Finset.sum_const, smul_eq_mul]
    have hRlt : ∑ s ∈ Rset, f s < m := by
      rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hRcard with h0 | h1
      · rw [Finset.card_eq_zero.1 h0, Finset.sum_empty]
        exact hm
      · obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.1 h1
        rw [hs₀, Finset.sum_singleton]
        have : s₀ ∈ Rset := hs₀ ▸ Finset.mem_singleton_self s₀
        exact (Finset.mem_filter.1 this).2.2
    have hdiv : n / m = Mset.card := by
      rw [hsum_split, add_comm, mul_comm Mset.card m, Nat.add_mul_div_left _ _ hm,
        Nat.div_eq_of_lt hRlt, zero_add]
    have hmod : n % m = ∑ s ∈ Rset, f s := by
      rw [hsum_split, mul_comm Mset.card m, Nat.mul_add_mod, Nat.mod_eq_of_lt hRlt]
    have hprod_eq : (∏ s : ι, (f s).factorial) =
        m.factorial ^ Mset.card * (∑ s ∈ Rset, f s).factorial := by
      have hpart : ∀ s : ι, (f s).factorial =
          (if f s = m then m.factorial else 1) *
          (if 0 < f s ∧ f s < m then (f s).factorial else 1) := by
        intro s
        have h := hle s
        by_cases hm' : f s = m
        · simp [hm']
        · have hlt' : f s < m := lt_of_le_of_ne h hm'
          by_cases hp' : 0 < f s
          · simp [hm', hp', hlt']
          · have hz : f s = 0 := by omega
            rw [hz, Nat.factorial_zero, if_neg (by omega), if_neg (by omega), mul_one]
      calc ∏ s : ι, (f s).factorial
          = ∏ s : ι, ((if f s = m then m.factorial else 1) *
              (if 0 < f s ∧ f s < m then (f s).factorial else 1)) :=
            Finset.prod_congr rfl fun s _ => hpart s
        _ = (∏ s : ι, if f s = m then m.factorial else 1) *
            (∏ s : ι, if 0 < f s ∧ f s < m then (f s).factorial else 1) := Finset.prod_mul_distrib
        _ = m.factorial ^ Mset.card * (∑ s ∈ Rset, f s).factorial := by
            rw [← Finset.prod_filter, ← Finset.prod_filter]
            change (∏ s ∈ Mset, m.factorial) * (∏ s ∈ Rset, (f s).factorial) = _
            congr 1
            · simp [Finset.prod_const]
            · rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hRcard with h0 | h1
              · rw [Finset.card_eq_zero.1 h0, Finset.prod_empty, Finset.sum_empty,
                  Nat.factorial_zero]
              · obtain ⟨s₀, hs₀⟩ := Finset.card_eq_one.1 h1
                rw [hs₀, Finset.prod_singleton, Finset.sum_singleton]
    rw [hprod_eq, hdiv, hmod]
  have hmain : ∀ (k : ℕ) (f : ι → ℕ), ∑ s : ι, f s = n → (∀ s : ι, f s ≤ m) →
      n ^ 2 - ∑ s : ι, (f s) ^ 2 ≤ k →
      (∏ s : ι, (f s).factorial) ≤ (m.factorial ^ (n / m)) * (n % m).factorial := by
    intro k
    induction k with
    | zero =>
      intro f hsum hle hk
      have hsq_le : ∑ s : ι, (f s) ^ 2 ≤ n ^ 2 := by rw [← hsum]; exact hsum_sq_le f
      refine hbase f hsum hle ?_
      rintro ⟨s₁, s₂, hne, hpos1, h12, _⟩
      let T := (Finset.univ.erase s₁).erase s₂
      have hsub : (Finset.univ : Finset ι) = insert s₁ (insert s₂ T) := by
        ext s; simp [T, Finset.mem_erase]; tauto
      have hs1_not : s₁ ∉ insert s₂ T := by simp [T, hne]
      have hs2_not : s₂ ∉ T := by simp [T]
      have hsum_T : ∑ i ∈ T, (f i) ^ 2 ≤ (∑ i ∈ T, f i) ^ 2 := by
        clear hsub hs1_not hs2_not hsum hk hsq_le
        induction T using Finset.induction with
        | empty => simp
        | insert a s ha ih =>
          rw [Finset.sum_insert ha, Finset.sum_insert ha, add_sq]
          have : 0 ≤ 2 * f a * ∑ i ∈ s, f i := Nat.zero_le _
          omega
      have hsum_split : n = f s₁ + f s₂ + ∑ i ∈ T, f i := by
        rw [← hsum, hsub, Finset.sum_insert hs1_not, Finset.sum_insert hs2_not, add_assoc]
      have hsq_split : ∑ s : ι, (f s) ^ 2 = (f s₁) ^ 2 + (f s₂) ^ 2 + ∑ i ∈ T, (f i) ^ 2 := by
        rw [hsub, Finset.sum_insert hs1_not, Finset.sum_insert hs2_not, add_assoc]
      have hlt : ∑ s : ι, (f s) ^ 2 < n ^ 2 := by
        have hpos2 : 0 < f s₂ := by omega
        have h1 : (f s₁) ^ 2 + (f s₂) ^ 2 < (f s₁ + f s₂) ^ 2 := by
          rw [add_sq]; nlinarith [hpos1, hpos2]
        have h2 : (f s₁ + f s₂) ^ 2 + ∑ i ∈ T, (f i) ^ 2 ≤ (f s₁ + f s₂ + ∑ i ∈ T, f i) ^ 2 := by
          calc (f s₁ + f s₂) ^ 2 + ∑ i ∈ T, (f i) ^ 2
              ≤ (f s₁ + f s₂) ^ 2 + (∑ i ∈ T, f i) ^ 2 := Nat.add_le_add_left hsum_T _
            _ ≤ (f s₁ + f s₂) ^ 2 + 2 * (f s₁ + f s₂) * (∑ i ∈ T, f i) + (∑ i ∈ T, f i) ^ 2 := by
                omega
            _ = (f s₁ + f s₂ + ∑ i ∈ T, f i) ^ 2 := (add_sq _ _).symm
        rw [hsq_split, hsum_split]
        omega
      omega
    | succ k ih =>
      intro f hsum hle hk
      by_cases hpair : ∃ s₁ s₂ : ι, s₁ ≠ s₂ ∧ 0 < f s₁ ∧ f s₁ ≤ f s₂ ∧ f s₂ < m
      · obtain ⟨s₁, s₂, hne, hpos1, h12, hlt2⟩ := hpair
        let f' : ι → ℕ := fun s => if s = s₁ then f s₁ - 1 else if s = s₂ then f s₂ + 1 else f s
        have hsum' : ∑ s : ι, f' s = n := by
          rw [← hsum]
          have hsub : (Finset.univ : Finset ι) = insert s₁ (insert s₂ ((Finset.univ.erase s₁).erase s₂)) := by
            ext s; simp [Finset.mem_erase]; tauto
          have hs1_not : s₁ ∉ insert s₂ ((Finset.univ.erase s₁).erase s₂) := by simp [hne]
          have hs2_not : s₂ ∉ (Finset.univ.erase s₁).erase s₂ := by simp
          rw [hsub]
          simp only [Finset.sum_insert hs1_not, Finset.sum_insert hs2_not]
          have h1 : f' s₁ = f s₁ - 1 := by simp [f']
          have h2 : f' s₂ = f s₂ + 1 := by simp [f', hne.symm]
          have hrest : ∑ s ∈ (Finset.univ.erase s₁).erase s₂, f' s =
              ∑ s ∈ (Finset.univ.erase s₁).erase s₂, f s := by
            refine Finset.sum_congr rfl fun s hs => ?_
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs
            simp [f', hs.1, hs.2]
          rw [h1, h2, hrest]
          omega
        have hle' : ∀ s : ι, f' s ≤ m := by
          intro s
          dsimp [f']
          split_ifs with h1 h2
          · exact Nat.le_trans (Nat.sub_le _ _) (hle s₁)
          · omega
          · exact hle s
        have hfac : (∏ s : ι, (f s).factorial) ≤ ∏ s : ι, (f' s).factorial := by
          have hsub : (Finset.univ : Finset ι) = insert s₁ (insert s₂ ((Finset.univ.erase s₁).erase s₂)) := by
            ext s; simp [Finset.mem_erase]; tauto
          have hs1_not : s₁ ∉ insert s₂ ((Finset.univ.erase s₁).erase s₂) := by simp [hne]
          have hs2_not : s₂ ∉ (Finset.univ.erase s₁).erase s₂ := by simp
          rw [hsub]
          simp only [Finset.prod_insert hs1_not, Finset.prod_insert hs2_not]
          have h1 : f' s₁ = f s₁ - 1 := by simp [f']
          have h2 : f' s₂ = f s₂ + 1 := by simp [f', hne.symm]
          have hrest : ∏ s ∈ (Finset.univ.erase s₁).erase s₂, (f' s).factorial =
              ∏ s ∈ (Finset.univ.erase s₁).erase s₂, (f s).factorial := by
            refine Finset.prod_congr rfl fun s hs => ?_
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs
            simp [f', hs.1, hs.2]
          rw [h1, h2, hrest]
          have hmul : (f s₁).factorial * (f s₂).factorial ≤
              (f s₁ - 1).factorial * (f s₂ + 1).factorial := by
            have hpred : (f s₁).factorial = f s₁ * (f s₁ - 1).factorial :=
              (Nat.mul_factorial_pred hpos1.ne').symm
            have hsucc : (f s₂ + 1).factorial = (f s₂ + 1) * (f s₂).factorial :=
              Nat.factorial_succ (f s₂)
            rw [hpred, hsucc]
            calc f s₁ * (f s₁ - 1).factorial * (f s₂).factorial
                = f s₁ * ((f s₁ - 1).factorial * (f s₂).factorial) := by ring
              _ ≤ (f s₂ + 1) * ((f s₁ - 1).factorial * (f s₂).factorial) :=
                  Nat.mul_le_mul_right _ (by omega)
              _ = (f s₁ - 1).factorial * ((f s₂ + 1) * (f s₂).factorial) := by ring
          rw [← mul_assoc, ← mul_assoc]
          exact Nat.mul_le_mul_right _ hmul
        have hsq_inc : ∑ s : ι, (f s) ^ 2 + 1 ≤ ∑ s : ι, (f' s) ^ 2 := by
          have hsub : (Finset.univ : Finset ι) = insert s₁ (insert s₂ ((Finset.univ.erase s₁).erase s₂)) := by
            ext s; simp [Finset.mem_erase]; tauto
          have hs1_not : s₁ ∉ insert s₂ ((Finset.univ.erase s₁).erase s₂) := by simp [hne]
          have hs2_not : s₂ ∉ (Finset.univ.erase s₁).erase s₂ := by simp
          rw [hsub]
          simp only [Finset.sum_insert hs1_not, Finset.sum_insert hs2_not]
          have h1 : f' s₁ = f s₁ - 1 := by simp [f']
          have h2 : f' s₂ = f s₂ + 1 := by simp [f', hne.symm]
          have hrest : ∑ s ∈ (Finset.univ.erase s₁).erase s₂, (f' s) ^ 2 =
              ∑ s ∈ (Finset.univ.erase s₁).erase s₂, (f s) ^ 2 := by
            refine Finset.sum_congr rfl fun s hs => ?_
            simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hs
            simp [f', hs.1, hs.2]
          rw [h1, h2, hrest]
          let a := f s₁ - 1
          have ha : f s₁ = a + 1 := (Nat.sub_add_cancel hpos1).symm
          rw [ha] at h12 ⊢
          simp only [Nat.add_sub_cancel]
          nlinarith [h12]
        have hsq_le' : ∑ s : ι, (f' s) ^ 2 ≤ n ^ 2 := by rw [← hsum']; exact hsum_sq_le f'
        have hk' : n ^ 2 - ∑ s : ι, (f' s) ^ 2 ≤ k := by omega
        exact hfac.trans (ih f' hsum' hle' hk')
      · exact hbase f hsum hle hpair
  exact hmain (n ^ 2 - ∑ s : ι, (f s) ^ 2) f hsum hle le_rfl

open Classical in
private lemma count_perms_for_list {n m : ℕ} (hm : 1 ≤ m) (L : List (Gate n m))
    (hcover : (⋃ g ∈ L, Set.range g.cols) = Set.univ) :
    (Finset.univ.filter fun σ : Perm (Fin n) =>
      ∀ g ∈ L, Set.range (σ ∘ g.cols) ⊆ Set.range g.rows).card ≤
      (m.factorial ^ (n / m)) * (n % m).factorial := by
  classical
  let goodPerms := Finset.univ.filter fun σ : Perm (Fin n) =>
    ∀ g ∈ L, Set.range (σ ∘ g.cols) ⊆ Set.range g.rows
  by_cases hne : goodPerms.Nonempty
  · obtain ⟨σ₀, hσ₀⟩ := hne
    have hσ₀_prop : ∀ g ∈ L, Set.range (σ₀ ∘ g.cols) ⊆ Set.range g.rows :=
      (Finset.mem_filter.1 hσ₀).2
    let ctag : Fin n → Finset (Fin L.length) :=
      fun j => Finset.univ.filter fun k => j ∈ Set.range (L[k]).cols
    let rtag : Fin n → Finset (Fin L.length) :=
      fun i => Finset.univ.filter fun k => i ∈ Set.range (L[k]).rows
    have hbij_eq : ∀ σ : Perm (Fin n),
        (∀ g ∈ L, Set.range (σ ∘ g.cols) ⊆ Set.range g.rows) →
        ∀ j : Fin n, rtag (σ j) = ctag j := by
      intro σ hσ j
      ext k
      simp only [rtag, ctag, Finset.mem_filter, Finset.mem_univ, true_and]
      have hkL : L[k] ∈ L := List.getElem_mem k.2
      have hsub := hσ L[k] hkL
      have hcard : (Finset.univ.image (σ ∘ (L[k]).cols)).card =
          (Finset.univ.image (L[k]).rows).card := by
        rw [Finset.card_image_of_injective _ (σ.injective.comp (L[k]).cols.injective),
          Finset.card_image_of_injective _ (L[k]).rows.injective]
      have hsubFin : Finset.univ.image (σ ∘ (L[k]).cols) ⊆ Finset.univ.image (L[k]).rows := by
        intro x hx
        rw [Finset.mem_image] at hx ⊢
        obtain ⟨c, _, rfl⟩ := hx
        obtain ⟨r, hr⟩ := hsub ⟨c, rfl⟩
        exact ⟨r, Finset.mem_univ r, hr⟩
      have heqFin := Finset.eq_of_subset_of_card_le hsubFin (le_of_eq hcard.symm)
      constructor
      · intro hr
        obtain ⟨r, hr_eq⟩ := hr
        have hmem : σ j ∈ Finset.univ.image (L[k]).rows :=
          Finset.mem_image.2 ⟨r, Finset.mem_univ r, hr_eq⟩
        rw [← heqFin, Finset.mem_image] at hmem
        obtain ⟨c, _, hc⟩ := hmem
        exact ⟨c, σ.injective hc⟩
      · intro hc
        obtain ⟨c, hc_eq⟩ := hc
        exact hsub ⟨c, congrArg σ hc_eq⟩
    have hτ_pres : ∀ σ ∈ goodPerms, ∀ j : Fin n, ctag ((σ₀⁻¹ * σ) j) = ctag j := by
      intro σ hσ j
      have hσ_prop := (Finset.mem_filter.1 hσ).2
      have h1 : rtag (σ j) = ctag j := hbij_eq σ hσ_prop j
      have h2 : rtag (σ₀ ((σ₀⁻¹ * σ) j)) = ctag ((σ₀⁻¹ * σ) j) :=
        hbij_eq σ₀ hσ₀_prop ((σ₀⁻¹ * σ) j)
      have h3 : σ₀ ((σ₀⁻¹ * σ) j) = σ j := by simp [Perm.mul_apply]
      rw [h3, h1] at h2
      exact h2.symm
    let F_fib : Finset (Fin L.length) → Type := fun S => {j : Fin n // ctag j = S}
    let mapPerm : goodPerms → (∀ S : Finset (Fin L.length), Perm (F_fib S)) :=
      fun ⟨σ, hσ⟩ S =>
        let τ := σ₀⁻¹ * σ
        have hpres : ∀ j : Fin n, ctag (τ j) = ctag j := hτ_pres σ hσ
        { toFun := fun ⟨j, hj⟩ => ⟨τ j, (hpres j).trans hj⟩
          invFun := fun ⟨j, hj⟩ => ⟨τ⁻¹ j, by
            have h1 := hpres (τ⁻¹ j)
            have h2 : τ (τ⁻¹ j) = j := τ.apply_symm_apply j
            rw [h2] at h1
            exact h1.symm.trans hj⟩
          left_inv := fun ⟨j, _⟩ => Subtype.ext (τ.symm_apply_apply j)
          right_inv := fun ⟨j, _⟩ => Subtype.ext (τ.apply_symm_apply j) }
    have hmap_inj : Function.Injective mapPerm := by
      intro ⟨σ₁, hσ₁⟩ ⟨σ₂, hσ₂⟩ heq
      ext j
      have hS := congrFun heq (ctag j)
      have hj := congrArg (fun f => (f ⟨j, rfl⟩).1) hS
      change (σ₀⁻¹ * σ₁) j = (σ₀⁻¹ * σ₂) j at hj
      simp only [Perm.mul_apply] at hj
      exact congrArg Fin.val (σ₀⁻¹.injective hj)
    have hcard_le : goodPerms.card ≤
        Fintype.card (∀ S : Finset (Fin L.length), Perm (F_fib S)) := by
      rw [← Fintype.card_coe goodPerms]
      exact Fintype.card_le_of_injective mapPerm hmap_inj
    rw [Fintype.card_pi] at hcard_le
    have hperm_card : ∀ S, Fintype.card (Perm (F_fib S)) = (Fintype.card (F_fib S)).factorial :=
      fun S => Fintype.card_perm
    simp_rw [hperm_card] at hcard_le
    refine hcard_le.trans ?_
    refine prod_factorial_le_div_mod m n hm (fun S => Fintype.card (F_fib S)) ?_ ?_
    · have hsum_eq : ∑ S : Finset (Fin L.length), Fintype.card (F_fib S) =
          Fintype.card (Σ S : Finset (Fin L.length), F_fib S) := by
        rw [Fintype.card_sigma]
      rw [hsum_eq]
      let e : (Σ S : Finset (Fin L.length), F_fib S) ≃ Fin n :=
        { toFun := fun x => x.2.1
          invFun := fun j => ⟨ctag j, ⟨j, rfl⟩⟩
          left_inv := fun ⟨S, ⟨j, hj⟩⟩ => by subst hj; rfl
          right_inv := fun _ => rfl }
      rw [Fintype.card_congr e, Fintype.card_fin]
    · intro S
      by_cases hSne : Nonempty (F_fib S)
      · obtain ⟨⟨j₀, hj₀⟩⟩ := hSne
        have hj₀_cov : j₀ ∈ ⋃ g ∈ L, Set.range g.cols := hcover ▸ Set.mem_univ j₀
        simp only [Set.mem_iUnion] at hj₀_cov
        obtain ⟨g, hg, c₀, hc₀⟩ := hj₀_cov
        obtain ⟨k, hk_lt, hk_eq⟩ := List.mem_iff_getElem.1 hg
        let idx : Fin L.length := ⟨k, hk_lt⟩
        have hk_mem : idx ∈ S := by
          rw [← hj₀]
          simp only [ctag, Finset.mem_filter, Finset.mem_univ, true_and, idx]
          subst hk_eq
          exact ⟨c₀, hc₀⟩
        let inj : F_fib S → Fin (L[idx]).order := fun ⟨j, hj⟩ =>
          have hj_mem : idx ∈ ctag j := hj ▸ hk_mem
          have hrange : j ∈ Set.range (L[idx]).cols := (Finset.mem_filter.1 hj_mem).2
          hrange.choose
        have hinj : Function.Injective inj := by
          intro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ heq
          have h1 : (L[idx]).cols (inj ⟨j₁, hj₁⟩) = j₁ :=
            ((Finset.mem_filter.1 (hj₁ ▸ hk_mem)).2).choose_spec
          have h2 : (L[idx]).cols (inj ⟨j₂, hj₂⟩) = j₂ :=
            ((Finset.mem_filter.1 (hj₂ ▸ hk_mem)).2).choose_spec
          rw [heq] at h1
          exact Subtype.ext (h1.symm.trans h2)
        calc Fintype.card (F_fib S) ≤ Fintype.card (Fin (L[idx]).order) :=
              Fintype.card_le_of_injective inj hinj
          _ = (L[idx]).order := Fintype.card_fin _
          _ ≤ m := (L[idx]).le_bound
      · rw [Fintype.card_eq_zero_iff.2 (not_nonempty_iff.1 hSne)]
        exact Nat.zero_le m
  · change goodPerms.card ≤ _
    rw [Finset.not_nonempty_iff_eq_empty.1 hne, Finset.card_empty]
    exact Nat.zero_le _

end OMA.P_mo_384833

theorem OMA.solution : type_of% @OMA.S_mo_384833.main := by
  intro n m s hn hm hmn F hF
  classical
  constructor
  · let evenSet := Finset.univ.filter (fun σ : Equiv.Perm (Fin n) => Equiv.Perm.sign σ = 1)
    let termSet : Fin s → Finset (Equiv.Perm (Fin n)) := fun t =>
      if (⋃ g ∈ F t, Set.range g.cols) = Set.univ then
        Finset.univ.filter (fun σ : Equiv.Perm (Fin n) =>
          ∀ g ∈ F t, Set.range (σ ∘ g.cols) ⊆ Set.range g.rows)
      else ∅
    have hcov : evenSet ⊆ Finset.univ.biUnion termSet := by
      intro σ hσ
      have hsign : Equiv.Perm.sign σ = 1 := (Finset.mem_filter.1 hσ).2
      obtain ⟨t, ht1, ht2⟩ := OMA.P_mo_384833.formula_cover_perm F hF σ hsign
      rw [Finset.mem_biUnion]
      refine ⟨t, Finset.mem_univ t, ?_⟩
      simp only [termSet, if_pos ht2, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ht1
    have hcard_le : evenSet.card ≤ ∑ t : Fin s, (termSet t).card :=
      (Finset.card_le_card hcov).trans Finset.card_biUnion_le
    have hterm_le : ∀ t : Fin s, (termSet t).card ≤ (m.factorial ^ (n / m)) * (n % m).factorial := by
      intro t
      dsimp only [termSet]
      split_ifs with h
      · exact OMA.P_mo_384833.count_perms_for_list hm (F t) h
      · simp
    have hsum_le : ∑ t : Fin s, (termSet t).card ≤
        s * ((m.factorial ^ (n / m)) * (n % m).factorial) := by
      calc ∑ t : Fin s, (termSet t).card
          ≤ ∑ _t : Fin s, ((m.factorial ^ (n / m)) * (n % m).factorial) :=
            Finset.sum_le_sum fun t _ => hterm_le t
        _ = s * ((m.factorial ^ (n / m)) * (n % m).factorial) := by
            simp [Finset.sum_const, smul_eq_mul]
    have heven := OMA.P_mo_384833.card_even_perms hn
    have hfin := hcard_le.trans hsum_le
    calc n.factorial = 2 * evenSet.card := heven.symm
      _ ≤ 2 * (s * ((m.factorial ^ (n / m)) * (n % m).factorial)) := Nat.mul_le_mul_left 2 hfin
      _ = 2 * s * (m.factorial ^ (n / m)) * (n % m).factorial := by ring
  · intro d hd
    obtain ⟨t, _, ht_cov⟩ :=
      OMA.P_mo_384833.formula_cover_perm F hF (Equiv.refl (Fin n)) (by simp)
    have hsum_ge : n ≤ ((F t).map OMA.S_mo_384833.Gate.order).sum := by
      have hsub : (Finset.univ : Finset (Fin n)) ⊆
          (F t).foldr (fun g acc => Finset.univ.image g.cols ∪ acc) ∅ := by
        intro j _
        have hj : j ∈ ⋃ g ∈ F t, Set.range g.cols := ht_cov ▸ Set.mem_univ j
        simp only [Set.mem_iUnion] at hj
        obtain ⟨g, hg, c, hc⟩ := hj
        clear ht_cov
        generalize F t = L at hg ⊢
        induction L with
        | nil => cases hg
        | cons g' gs ih =>
          simp only [List.foldr_cons, Finset.mem_union]
          rcases List.mem_cons.1 hg with rfl | hgs
          · left
            exact Finset.mem_image.2 ⟨c, Finset.mem_univ c, hc⟩
          · right
            exact ih hgs
      have hcard1 : n ≤ ((F t).foldr (fun g acc => Finset.univ.image g.cols ∪ acc) ∅).card := by
        have := Finset.card_le_card hsub
        simpa using this
      have hcard2 : ∀ L : List (OMA.S_mo_384833.Gate n m),
          (L.foldr (fun g acc => Finset.univ.image g.cols ∪ acc) ∅).card ≤
          (L.map OMA.S_mo_384833.Gate.order).sum := by
        intro L
        induction L with
        | nil => simp
        | cons g gs ih =>
          simp only [List.foldr_cons, List.map_cons, List.sum_cons]
          refine (Finset.card_union_le _ _).trans (Nat.add_le_add ?_ ih)
          calc (Finset.univ.image g.cols).card ≤ (Finset.univ : Finset (Fin g.order)).card :=
                Finset.card_image_le
            _ = g.order := Fintype.card_fin g.order
      exact hcard1.trans (hcard2 (F t))
    have hsum_le : ((F t).map OMA.S_mo_384833.Gate.order).sum ≤ m * d := by
      have h1 : ∀ L : List (OMA.S_mo_384833.Gate n m),
          (L.map OMA.S_mo_384833.Gate.order).sum ≤ m * L.length := by
        intro L
        induction L with
        | nil => simp
        | cons g gs ih =>
          simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_succ]
          have hg := g.le_bound
          omega
      exact (h1 (F t)).trans (Nat.mul_le_mul_left m (hd t))
    exact hsum_ge.trans hsum_le
