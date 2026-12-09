import OMAStatements.S_mo_234405

namespace OMA_mo_234405

open OMA.S_mo_234405

private lemma rank_eq_zero_iff {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (A : Matrix α β K) : A.rank = 0 ↔ A = 0 := by
  constructor
  · intro h
    have hbot : LinearMap.range A.mulVecLin = ⊥ :=
      Submodule.finrank_eq_zero.mp h
    ext i j
    have hj : A.mulVecLin (Pi.single j 1) ∈ LinearMap.range A.mulVecLin :=
      LinearMap.mem_range_self _ _
    rw [hbot, Submodule.mem_bot] at hj
    have := congr_fun hj i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply] at this
    rw [Finset.sum_eq_single j] at this
    · simpa using this
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  · intro h
    subst h
    simp [Matrix.rank]

private lemma rank_le_card {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    (A : Matrix α β K) : A.rank ≤ Fintype.card α := by
  calc A.rank = Module.finrank K (LinearMap.range A.mulVecLin) := rfl
    _ ≤ Module.finrank K (α → K) := Submodule.finrank_le _
    _ = Fintype.card α := Module.finrank_pi K

private lemma rank_diag_indicator {K : Type*} [Field K] {α : Type*} [Fintype α] [DecidableEq α]
    (S : Finset α) :
    (Matrix.diagonal (fun p : α => if p ∈ S then (1 : K) else 0)).rank = S.card := by
  let D : Matrix α α K := Matrix.diagonal (fun p : α => if p ∈ S then (1 : K) else 0)
  have hrange : LinearMap.range D.mulVecLin =
      Submodule.span K (Set.range (fun p : S => Pi.single (M := fun _ => K) p.1 (1 : K))) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hy : D.mulVecLin x = ∑ p ∈ S, x p • Pi.single (M := fun _ => K) p (1 : K) := by
        ext i
        simp only [D, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul, Pi.single_apply]
        by_cases hi : i ∈ S
        · simp [hi]
        · simp [hi]
      rw [hy]
      exact Submodule.sum_mem _ (fun p hp =>
        Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨p, hp⟩, rfl⟩))
    · rw [Submodule.span_le]
      rintro _ ⟨⟨p, hp⟩, rfl⟩
      refine ⟨Pi.single p 1, ?_⟩
      ext i
      simp only [D, Matrix.mulVecLin_apply, Matrix.mulVec_diagonal, Pi.single_apply]
      by_cases hip : i = p
      · subst hip; simp [hp]
      · simp [hip]
  have hind : LinearIndependent K (fun p : S => Pi.single (M := fun _ => K) p.1 (1 : K)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc p
    have h0 := congr_fun hc p.1
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.single_apply, Pi.zero_apply] at h0
    rw [Finset.sum_eq_single p] at h0
    · simpa using h0
    · intro q _ hqp
      have : p.1 ≠ q.1 := fun h => hqp (Subtype.ext h.symm)
      simp [this]
    · intro hp; exact (hp (Finset.mem_univ p)).elim
  change Module.finrank K (LinearMap.range D.mulVecLin) = S.card
  rw [hrange, finrank_span_eq_card hind, Fintype.card_coe]

private lemma rank_outer_le_one {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    (u : α → K) (v : β → K) :
    (Matrix.of (fun i j => u i * v j)).rank ≤ 1 := by
  let A : Matrix α β K := Matrix.of (fun i j => u i * v j)
  have hle : LinearMap.range A.mulVecLin ≤ Submodule.span K ({u} : Set (α → K)) := by
    rintro y ⟨x, rfl⟩
    have hy : A.mulVecLin x = (∑ j : β, v j * x j) • u := by
      ext i
      simp only [A, Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.of_apply,
        Pi.smul_apply, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun j _ => by ring)
    rw [hy]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton u))
  calc A.rank = Module.finrank K (LinearMap.range A.mulVecLin) := rfl
    _ ≤ Module.finrank K (Submodule.span K ({u} : Set (α → K))) := Submodule.finrank_mono hle
    _ ≤ 1 := finrank_span_le_card ({u} : Set (α → K))

private lemma rank_eq_one_iff_outer {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    [DecidableEq β] (A : Matrix α β K) :
    A.rank = 1 → ∃ (u : α → K) (v : β → K), ∀ i j, A i j = u i * v j := by
  intro hr
  have hpos : 0 < Module.finrank K (LinearMap.range A.mulVecLin) := by
    change 0 < A.rank; omega
  obtain ⟨u, hu, hu_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot (p := LinearMap.range A.mulVecLin) (by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact lt_irrefl 0 hpos)
  have hspan_eq : Submodule.span K ({u} : Set (α → K)) = LinearMap.range A.mulVecLin := by
    apply Submodule.eq_of_le_of_finrank_eq
    · rw [Submodule.span_le, Set.singleton_subset_iff]; exact hu
    · have h1 : Module.finrank K (Submodule.span K ({u} : Set (α → K))) = 1 :=
        finrank_span_singleton hu_ne
      exact h1.trans hr.symm
  have hcol : ∀ j : β, ∃ c : K, ∀ i : α, A i j = u i * c := by
    intro j
    have hj : A.mulVecLin (Pi.single j 1) ∈ Submodule.span K ({u} : Set (α → K)) := by
      rw [hspan_eq]; exact LinearMap.mem_range_self _ _
    rw [Submodule.mem_span_singleton] at hj
    obtain ⟨c, hc⟩ := hj
    refine ⟨c, fun i => ?_⟩
    have hi := congr_fun hc i
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.smul_apply,
      smul_eq_mul] at hi
    rw [Finset.sum_eq_single j] at hi
    · simp only [Pi.single_eq_same, mul_one] at hi
      rw [← hi, mul_comm]
    · intro k _ hkj; simp [Pi.single_eq_of_ne hkj]
    · intro h; exact (h (Finset.mem_univ j)).elim
  choose v hv using hcol
  exact ⟨u, v, fun i j => hv j i⟩

private lemma rank_kronecker {K : Type*} [Field K] {n : ℕ}
    (A B : Matrix (Fin n) (Fin n) K) :
    (Matrix.of (fun (p q : Fin n × Fin n) => A p.1 q.1 * B p.2 q.2)).rank = A.rank * B.rank := by
  let M : Matrix (Fin n × Fin n) (Fin n × Fin n) K :=
    Matrix.of (fun p q => A p.1 q.1 * B p.2 q.2)
  let rA := Module.finrank K (LinearMap.range A.mulVecLin)
  let rB := Module.finrank K (LinearMap.range B.mulVecLin)
  let bA : Module.Basis (Fin rA) K (LinearMap.range A.mulVecLin) :=
    Module.finBasis K (LinearMap.range A.mulVecLin)
  let bB : Module.Basis (Fin rB) K (LinearMap.range B.mulVecLin) :=
    Module.finBasis K (LinearMap.range B.mulVecLin)
  let e : Fin rA × Fin rB → (Fin n × Fin n → K) :=
    fun ab p => (bA ab.1).1 p.1 * (bB ab.2).1 p.2
  have hind : LinearIndependent K e := by
    rw [Fintype.linearIndependent_iff]
    intro c hc ab
    have h1 : ∀ j : Fin n,
        (∑ a : Fin rA, (∑ b : Fin rB, c (a, b) * (bB b).1 j) • (bA a).1) = 0 := by
      intro j
      ext i
      have hij := congr_fun hc (i, j)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, e] at hij ⊢
      rw [Fintype.sum_prod_type] at hij
      convert hij using 1
      refine Finset.sum_congr rfl (fun a _ => ?_)
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun b _ => by ring)
    have h2 : ∀ a : Fin rA, ∀ j : Fin n, ∑ b : Fin rB, c (a, b) * (bB b).1 j = 0 := by
      intro a j
      have hliA : LinearIndependent K (fun x : Fin rA => (bA x).1) :=
        bA.linearIndependent.map' (LinearMap.range A.mulVecLin).subtype (Submodule.ker_subtype _)
      exact Fintype.linearIndependent_iff.mp hliA _ (h1 j) a
    have h3 : (∑ b : Fin rB, c (ab.1, b) • (bB b).1) = 0 := by
      ext j
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      exact h2 ab.1 j
    have hliB : LinearIndependent K (fun y : Fin rB => (bB y).1) :=
      bB.linearIndependent.map' (LinearMap.range B.mulVecLin).subtype (Submodule.ker_subtype _)
    exact Fintype.linearIndependent_iff.mp hliB _ h3 ab.2
  have hrange : LinearMap.range M.mulVecLin = Submodule.span K (Set.range e) := by
    apply le_antisymm
    · rintro y ⟨x, rfl⟩
      have hcol : ∀ q : Fin n × Fin n,
          (fun p : Fin n × Fin n => M p q) ∈ Submodule.span K (Set.range e) := by
        intro q
        have hAq : (fun i => A i q.1) ∈ LinearMap.range A.mulVecLin := by
          refine ⟨Pi.single q.1 1, ?_⟩
          ext i
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single q.1]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro h; exact (h (Finset.mem_univ q.1)).elim
        have hBq : (fun j => B j q.2) ∈ LinearMap.range B.mulVecLin := by
          refine ⟨Pi.single q.2 1, ?_⟩
          ext j
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct]
          rw [Finset.sum_eq_single q.2]
          · simp
          · intro k _ hk; simp [Pi.single_eq_of_ne hk]
          · intro h; exact (h (Finset.mem_univ q.2)).elim
        have hArep := bA.sum_repr ⟨fun i => A i q.1, hAq⟩
        have hBrep := bB.sum_repr ⟨fun j => B j q.2, hBq⟩
        have hAfun : ∀ i, A i q.1 = ∑ a : Fin rA, (bA.repr ⟨fun i => A i q.1, hAq⟩ a) * (bA a).1 i := by
          intro i
          have h1 := congr_arg Subtype.val hArep
          rw [Submodule.coe_sum] at h1
          have h2 := congr_fun h1 i
          simpa [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using h2.symm
        have hBfun : ∀ j, B j q.2 = ∑ b : Fin rB, (bB.repr ⟨fun j => B j q.2, hBq⟩ b) * (bB b).1 j := by
          intro j
          have h1 := congr_arg Subtype.val hBrep
          rw [Submodule.coe_sum] at h1
          have h2 := congr_fun h1 j
          simpa [Finset.sum_apply, Submodule.coe_smul, Pi.smul_apply, smul_eq_mul] using h2.symm
        have hMq : (fun p : Fin n × Fin n => M p q) =
            ∑ ab : Fin rA × Fin rB,
              (bA.repr ⟨fun i => A i q.1, hAq⟩ ab.1 * bB.repr ⟨fun j => B j q.2, hBq⟩ ab.2) • e ab := by
          ext ⟨i, j⟩
          simp only [M, Matrix.of_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, e]
          rw [hAfun i, hBfun j, Fintype.sum_prod_type, Finset.sum_mul]
          refine Finset.sum_congr rfl (fun a _ => ?_)
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl (fun b _ => by ring)
        rw [hMq]
        exact Submodule.sum_mem _ (fun ab _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨ab, rfl⟩))
      have hMx : M.mulVecLin x = ∑ q : Fin n × Fin n, x q • (fun p => M p q) := by
        ext p
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Finset.sum_apply,
          Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl (fun q _ => mul_comm _ _)
      rw [hMx]
      exact Submodule.sum_mem _ (fun q _ => Submodule.smul_mem _ _ (hcol q))
    · rw [Submodule.span_le]
      rintro _ ⟨⟨a, b⟩, rfl⟩
      obtain ⟨xa, hxa⟩ := (bA a).2
      obtain ⟨xb, hxb⟩ := (bB b).2
      refine ⟨fun q => xa q.1 * xb q.2, ?_⟩
      ext ⟨i, j⟩
      have hi := congr_fun hxa i
      have hj := congr_fun hxb j
      simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct] at hi hj ⊢
      simp only [M, Matrix.of_apply, e, ← hi, ← hj]
      rw [Fintype.sum_prod_type, Finset.sum_mul]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl (fun l _ => by ring)
  change Module.finrank K (LinearMap.range M.mulVecLin) = rA * rB
  rw [hrange, finrank_span_eq_card hind, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin]

private lemma exists_max_rankN {K : Type} [RCLike K] {n : ℕ} (hn : 1 ≤ n)
    {R1 : ℕ} (hR1_lo : 1 ≤ R1) (hR1_hi : R1 ≤ n ^ 2) :
    ∃ t : Fin n → Fin n → Fin n → Fin n → K,
      (matM t).rank = R1 ∧ (matN t).rank = n ^ 2 := by
  let z0 : Fin n := ⟨0, by omega⟩
  let p0 : Fin n × Fin n := (z0, z0)
  have hcard_erase : (Finset.univ.erase p0).card = n ^ 2 - 1 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ p0), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin, sq]
  have hle_erase : R1 - 1 ≤ (Finset.univ.erase p0).card := by omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hle_erase
  have hp0_not_mem : p0 ∉ S := fun h => (Finset.mem_erase.mp (hS_sub h)).1 rfl
  let eps : K := (((n ^ 2 + 1 : ℕ) : ℝ) : K)⁻¹
  have hden_pos : (0 : ℝ) < (n ^ 2 + 1 : ℕ) := by positivity
  have heps_ne : eps ≠ 0 := by
    simp only [eps, ne_eq, inv_eq_zero]
    exact_mod_cast ne_of_gt hden_pos
  have heps_norm : ‖eps‖ = ((n ^ 2 + 1 : ℕ) : ℝ)⁻¹ := by
    simp only [eps, norm_inv, RCLike.norm_ofReal, abs_of_pos hden_pos]
  let v0 : Fin n × Fin n → K := fun p => if p.1 = p.2 then 1 else 0
  let t : Fin n → Fin n → Fin n → Fin n → K := fun i j k l =>
    v0 (i, j) * v0 (k, l) + eps * (if (i, j) ∈ S ∧ (k, l) = (i, j) then 1 else 0)
  refine ⟨t, ?_, ?_⟩
  · -- rank (matM t) = R1
    let g : Option S → (Fin n × Fin n → K) := fun o =>
      match o with
      | none => v0
      | some p => Pi.single p.1 1
    have hind : LinearIndependent K g := by
      rw [Fintype.linearIndependent_iff]
      intro c hc
      have hc0 : c none = 0 := by
        have h0 := congr_fun hc p0
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h0
        rw [Fintype.sum_option] at h0
        have hsum0 : ∑ x : S, c (some x) * g (some x) p0 = 0 := by
          refine Finset.sum_eq_zero (fun x _ => ?_)
          have hx : p0 ≠ x.1 := fun h => hp0_not_mem (h ▸ x.2)
          simp [g, Pi.single_eq_of_ne hx]
        rw [hsum0, add_zero] at h0
        simpa [g, v0, p0] using h0
      intro o
      cases o with
      | none => exact hc0
      | some p =>
        have hp := congr_fun hc p.1
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hp
        rw [Fintype.sum_option, hc0, zero_mul, zero_add] at hp
        rw [Finset.sum_eq_single p] at hp
        · simpa [g] using hp
        · intro q _ hqp
          have : p.1 ≠ q.1 := fun h => hqp (Subtype.ext h.symm)
          simp [g, Pi.single_eq_of_ne this]
        · intro h; exact (h (Finset.mem_univ p)).elim
    have hrange : LinearMap.range (matM t).mulVecLin = Submodule.span K (Set.range g) := by
      apply le_antisymm
      · rintro y ⟨x, rfl⟩
        have hMx : (matM t).mulVecLin x =
            (∑ q : Fin n × Fin n, v0 q * x q) • g none +
            ∑ p ∈ S, (eps * x p) • Pi.single (M := fun _ => K) p 1 := by
          ext p
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matM, t,
            Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply, g, Pi.single_apply]
          have h1 : ∑ q : Fin n × Fin n,
              (v0 p * v0 q + eps * (if p ∈ S ∧ q = p then 1 else 0)) * x q =
              (∑ q : Fin n × Fin n, v0 q * x q) * v0 p +
              ∑ q : Fin n × Fin n, eps * (if p ∈ S ∧ q = p then 1 else 0) * x q := by
            rw [Finset.sum_mul, ← Finset.sum_add_distrib]
            refine Finset.sum_congr rfl (fun q _ => by ring)
          rw [h1]
          congr 1
          by_cases hp : p ∈ S
          · rw [Finset.sum_eq_single p, Finset.sum_eq_single p]
            · simp [hp]
            · intro q _ hqp; simp [Ne.symm hqp]
            · intro h; exact (h hp).elim
            · intro q _ hqp; simp [hp, hqp]
            · intro h; exact (h (Finset.mem_univ p)).elim
          · rw [Finset.sum_eq_zero, Finset.sum_eq_zero]
            · intro q hq
              have : p ≠ q := fun h => hp (h ▸ hq)
              simp [this]
            · intro q _; simp [hp]
        rw [hMx]
        refine Submodule.add_mem _ (Submodule.smul_mem _ _ (Submodule.subset_span ⟨none, rfl⟩)) ?_
        exact Submodule.sum_mem _ (fun p hp =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨some ⟨p, hp⟩, rfl⟩))
      · rw [Submodule.span_le]
        rintro _ ⟨o, rfl⟩
        cases o with
        | none =>
          refine ⟨Pi.single p0 1, ?_⟩
          ext p
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matM, t, g]
          rw [Finset.sum_eq_single p0]
          · have hne : ¬ (p ∈ S ∧ p0 = p) := fun h => hp0_not_mem (h.2 ▸ h.1)
            simp [v0, p0, hne]
          · intro q _ hqp; simp [Pi.single_eq_of_ne hqp]
          · intro h; exact (h (Finset.mem_univ p0)).elim
        | some p =>
          refine ⟨eps⁻¹ • (Pi.single p.1 1 - v0 p.1 • Pi.single p0 1), ?_⟩
          ext r
          simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matM, t, g,
            Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
          have hcol : ∀ q : Fin n × Fin n,
              ∑ s : Fin n × Fin n,
                (v0 r * v0 s + eps * (if r ∈ S ∧ s = r then 1 else 0)) *
                  Pi.single (M := fun _ => K) q (1 : K) s =
              v0 r * v0 q + eps * (if r ∈ S ∧ q = r then 1 else 0) := by
            intro q
            rw [Finset.sum_eq_single q]
            · simp
            · intro s _ hsq; simp [Pi.single_eq_of_ne hsq]
            · intro h; exact (h (Finset.mem_univ q)).elim
          have hlin : ∑ s : Fin n × Fin n,
              (v0 r * v0 s + eps * (if r ∈ S ∧ s = r then 1 else 0)) *
                (eps⁻¹ * (Pi.single (M := fun _ => K) p.1 (1 : K) s -
                  v0 p.1 * Pi.single (M := fun _ => K) p0 (1 : K) s)) =
              eps⁻¹ * ((∑ s, (v0 r * v0 s + eps * (if r ∈ S ∧ s = r then 1 else 0)) *
                Pi.single (M := fun _ => K) p.1 (1 : K) s) -
                v0 p.1 * (∑ s, (v0 r * v0 s + eps * (if r ∈ S ∧ s = r then 1 else 0)) *
                  Pi.single (M := fun _ => K) p0 (1 : K) s)) := by
            rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
            refine Finset.sum_congr rfl (fun s _ => by ring)
          rw [hlin, hcol p.1, hcol p0]
          have hnot0 : ¬ (r ∈ S ∧ p0 = r) := fun h => hp0_not_mem (h.2 ▸ h.1)
          simp only [hnot0, if_false, mul_zero, add_zero, v0, p0, if_true, mul_one]
          by_cases hrp : r = p.1
          · subst hrp
            simp [p.2, heps_ne]
          · have hnotp : ¬ (r ∈ S ∧ p.1 = r) := fun h => hrp h.2.symm
            simp only [hnotp, if_false, mul_zero, add_zero, Pi.single_eq_of_ne hrp]
            rw [mul_comm (if r.1 = r.2 then (1 : K) else 0), sub_self, mul_zero]
    change Module.finrank K (LinearMap.range (matM t).mulVecLin) = R1
    rw [hrange, finrank_span_eq_card hind, Fintype.card_option, Fintype.card_coe, hS_card]
    omega
  · -- rank (matN t) = n ^ 2 via strict diagonal dominance (injective mulVecLin)
    have hinj : Function.Injective (matN t).mulVecLin := by
      rw [injective_iff_map_eq_zero]
      intro x hx
      by_contra hx0
      have hne_univ : (Finset.univ : Finset (Fin n × Fin n)).Nonempty := ⟨p0, Finset.mem_univ p0⟩
      obtain ⟨q0, _, hq0_max⟩ := Finset.exists_max_image Finset.univ (fun q => ‖x q‖) hne_univ
      have hpos : 0 < ‖x q0‖ := by
        rcases Function.ne_iff.mp hx0 with ⟨q1, hq1⟩
        exact lt_of_lt_of_le (norm_pos_iff.mpr hq1) (hq0_max q1 (Finset.mem_univ q1))
      have hrow0 : (matN t).mulVecLin x q0 = 0 := congr_fun hx q0
      have hdecomp : (matN t).mulVecLin x q0 =
          x q0 + eps * ∑ q : Fin n × Fin n,
            (if (q0.1, q.1) ∈ S ∧ (q0.2, q.2) = (q0.1, q.1) then (1 : K) else 0) * x q := by
        simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, matN, t, v0]
        have hsplit : ∑ q : Fin n × Fin n,
            ((if q0.1 = q.1 then (1 : K) else 0) * (if q0.2 = q.2 then 1 else 0) +
              eps * (if (q0.1, q.1) ∈ S ∧ (q0.2, q.2) = (q0.1, q.1) then 1 else 0)) * x q =
            (∑ q : Fin n × Fin n,
              (if q0.1 = q.1 then (1 : K) else 0) * (if q0.2 = q.2 then 1 else 0) * x q) +
            eps * ∑ q : Fin n × Fin n,
              (if (q0.1, q.1) ∈ S ∧ (q0.2, q.2) = (q0.1, q.1) then (1 : K) else 0) * x q := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl (fun q _ => by ring)
        rw [hsplit]
        congr 1
        rw [Finset.sum_eq_single q0]
        · simp
        · intro q _ hqq0
          by_cases h1 : q0.1 = q.1
          · have h2 : q0.2 ≠ q.2 := fun h => hqq0 (Prod.ext h1.symm h.symm)
            simp [h1, h2]
          · simp [h1]
        · intro h; exact (h (Finset.mem_univ q0)).elim
      rw [hdecomp] at hrow0
      have hxeq : x q0 = -(eps * ∑ q : Fin n × Fin n,
          (if (q0.1, q.1) ∈ S ∧ (q0.2, q.2) = (q0.1, q.1) then (1 : K) else 0) * x q) :=
        eq_neg_of_add_eq_zero_left hrow0
      have hbound : ‖x q0‖ ≤ ((n ^ 2 : ℕ) : ℝ) / ((n ^ 2 + 1 : ℕ) : ℝ) * ‖x q0‖ := by
        have hsum_le : ‖∑ q : Fin n × Fin n,
            (if (q0.1, q.1) ∈ S ∧ (q0.2, q.2) = (q0.1, q.1) then (1 : K) else 0) * x q‖ ≤
            ((n ^ 2 : ℕ) : ℝ) * ‖x q0‖ := by
          calc ‖∑ q : Fin n × Fin n,
                (if (q0.1, q.1) ∈ S ∧ (q0.2, q.2) = (q0.1, q.1) then (1 : K) else 0) * x q‖
              ≤ ∑ q : Fin n × Fin n,
                  ‖(if (q0.1, q.1) ∈ S ∧ (q0.2, q.2) = (q0.1, q.1) then (1 : K) else 0) * x q‖ :=
                norm_sum_le _ _
            _ ≤ ∑ _q : Fin n × Fin n, ‖x q0‖ := by
                refine Finset.sum_le_sum (fun q _ => ?_)
                split_ifs
                · simpa using hq0_max q (Finset.mem_univ q)
                · simp [norm_nonneg]
            _ = ((n ^ 2 : ℕ) : ℝ) * ‖x q0‖ := by
                simp [Fintype.card_prod, Fintype.card_fin, sq]
        calc ‖x q0‖
            = ‖-(eps * ∑ q : Fin n × Fin n,
                (if (q0.1, q.1) ∈ S ∧ (q0.2, q.2) = (q0.1, q.1) then (1 : K) else 0) * x q)‖ := by
              rw [hxeq]
          _ = ((n ^ 2 + 1 : ℕ) : ℝ)⁻¹ * ‖∑ q : Fin n × Fin n,
                (if (q0.1, q.1) ∈ S ∧ (q0.2, q.2) = (q0.1, q.1) then (1 : K) else 0) * x q‖ := by
              rw [norm_neg, norm_mul, heps_norm]
          _ ≤ ((n ^ 2 + 1 : ℕ) : ℝ)⁻¹ * (((n ^ 2 : ℕ) : ℝ) * ‖x q0‖) :=
              mul_le_mul_of_nonneg_left hsum_le (inv_nonneg.mpr (le_of_lt hden_pos))
          _ = ((n ^ 2 : ℕ) : ℝ) / ((n ^ 2 + 1 : ℕ) : ℝ) * ‖x q0‖ := by ring
      have hlt : ((n ^ 2 : ℕ) : ℝ) / ((n ^ 2 + 1 : ℕ) : ℝ) < 1 := by
        rw [div_lt_one hden_pos]
        exact_mod_cast Nat.lt_succ_self (n ^ 2)
      nlinarith
    have hker : LinearMap.ker (matN t).mulVecLin = ⊥ :=
      LinearMap.ker_eq_bot.mpr hinj
    have hfin := LinearMap.finrank_range_add_finrank_ker (matN t).mulVecLin
    rw [hker, finrank_bot, add_zero, Module.finrank_pi, Fintype.card_prod, Fintype.card_fin,
      ← sq] at hfin
    exact hfin

private lemma exists_rankN_one {K : Type} [RCLike K] {n a b : ℕ}
    (ha1 : 1 ≤ a) (han : a ≤ n) (hb1 : 1 ≤ b) (hbn : b ≤ n) :
    ∃ t : Fin n → Fin n → Fin n → Fin n → K,
      (matM t).rank = a * b ∧ (matN t).rank = 1 := by
  let A : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal (fun i : Fin n => if i.val < a then (1 : K) else 0)
  let B : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal (fun j : Fin n => if j.val < b then (1 : K) else 0)
  let t : Fin n → Fin n → Fin n → Fin n → K := fun i j k l => A i k * B j l
  refine ⟨t, ?_, ?_⟩
  · have hM : matM t = Matrix.of (fun (p q : Fin n × Fin n) => A p.1 q.1 * B p.2 q.2) := rfl
    rw [hM, rank_kronecker]
    have hA : A.rank = a := by
      let SA : Finset (Fin n) := Finset.univ.filter (fun i : Fin n => i.val < a)
      have hAeq : A = Matrix.diagonal (fun i : Fin n => if i ∈ SA then (1 : K) else 0) := by
        ext i j; simp [A, SA, Matrix.diagonal_apply]
      rw [hAeq, rank_diag_indicator]
      have hcard : SA.card = a := by
        have hbij : SA = (Finset.range a).attach.map
            ⟨fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) han⟩,
              fun x y h => Subtype.ext (congr_arg Fin.val h)⟩ := by
          ext i
          simp only [SA, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists]
          constructor
          · intro hi; exact ⟨i.val, Finset.mem_range.mpr hi, Fin.ext rfl⟩
          · rintro ⟨m, hm, rfl⟩; exact Finset.mem_range.mp hm
        rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
      exact hcard
    have hB : B.rank = b := by
      let SB : Finset (Fin n) := Finset.univ.filter (fun j : Fin n => j.val < b)
      have hBeq : B = Matrix.diagonal (fun j : Fin n => if j ∈ SB then (1 : K) else 0) := by
        ext i j; simp [B, SB, Matrix.diagonal_apply]
      rw [hBeq, rank_diag_indicator]
      have hcard : SB.card = b := by
        have hbij : SB = (Finset.range b).attach.map
            ⟨fun x => ⟨x.1, lt_of_lt_of_le (Finset.mem_range.mp x.2) hbn⟩,
              fun x y h => Subtype.ext (congr_arg Fin.val h)⟩ := by
          ext j
          simp only [SB, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
            Finset.mem_attach, Subtype.exists]
          constructor
          · intro hj; exact ⟨j.val, Finset.mem_range.mpr hj, Fin.ext rfl⟩
          · rintro ⟨m, hm, rfl⟩; exact Finset.mem_range.mp hm
        rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
      exact hcard
    rw [hA, hB]
  · have hle : (matN t).rank ≤ 1 :=
      rank_outer_le_one (fun p : Fin n × Fin n => A p.1 p.2) (fun q : Fin n × Fin n => B q.1 q.2)
    have hne : matN t ≠ 0 := by
      intro h0
      have h00 := congr_fun (congr_fun h0 (⟨0, by omega⟩, ⟨0, by omega⟩))
        (⟨0, by omega⟩, ⟨0, by omega⟩)
      simp [matN, t, A, B] at h00
      omega
    have hpos : 0 < (matN t).rank := Nat.pos_of_ne_zero (mt (rank_eq_zero_iff _).mp hne)
    omega

private lemma rank_add_outer_le_two {K : Type*} [Field K] {α β : Type*} [Fintype α] [Fintype β]
    (u1 u2 : α → K) (v1 v2 : β → K) :
    (Matrix.of (fun i j => u1 i * v1 j + u2 i * v2 j)).rank ≤ 2 := by
  let M1 : Matrix α β K := Matrix.of (fun i j => u1 i * v1 j)
  let M2 : Matrix α β K := Matrix.of (fun i j => u2 i * v2 j)
  let M : Matrix α β K := Matrix.of (fun i j => u1 i * v1 j + u2 i * v2 j)
  have hMeq : M = M1 + M2 := by ext i j; rfl
  have hle_sup : LinearMap.range M.mulVecLin ≤
      LinearMap.range M1.mulVecLin ⊔ LinearMap.range M2.mulVecLin := by
    rintro y ⟨x, rfl⟩
    rw [hMeq, Matrix.mulVecLin_add, LinearMap.add_apply]
    exact Submodule.add_mem_sup (LinearMap.mem_range_self _ _) (LinearMap.mem_range_self _ _)
  have hsup := Submodule.finrank_sup_add_finrank_inf_eq
    (LinearMap.range M1.mulVecLin) (LinearMap.range M2.mulVecLin)
  have h1 : Module.finrank K (LinearMap.range M1.mulVecLin) ≤ 1 := rank_outer_le_one u1 v1
  have h2 : Module.finrank K (LinearMap.range M2.mulVecLin) ≤ 1 := rank_outer_le_one u2 v2
  have hle_r : Module.finrank K (LinearMap.range M.mulVecLin) ≤
      Module.finrank K ↥(LinearMap.range M1.mulVecLin ⊔ LinearMap.range M2.mulVecLin) :=
    Submodule.finrank_mono hle_sup
  change Module.finrank K (LinearMap.range M.mulVecLin) ≤ 2
  omega

private lemma exists_rankN_two {K : Type} [RCLike K] {n R1 : ℕ}
    (hn : 1 ≤ n) (hR1_lo : 1 ≤ R1) (hR1_hi : R1 ≤ n ^ 2)
    (hnotprod : ¬ ∃ a b : ℕ, 1 ≤ a ∧ a ≤ n ∧ 1 ≤ b ∧ b ≤ n ∧ a * b = R1) :
    ∃ t : Fin n → Fin n → Fin n → Fin n → K,
      (matM t).rank = R1 ∧ (matN t).rank = 2 := by
  let q := R1 / n
  let r := R1 % n
  have hdiv : q * n + r = R1 := by
    rw [mul_comm]
    exact Nat.div_add_mod R1 n
  have hr_lt : r < n := Nat.mod_lt R1 (by omega)
  have hr_pos : 1 ≤ r := by
    by_contra hr0
    have hr_eq : r = 0 := by omega
    have hq_pos : 1 ≤ q := by nlinarith
    have hq_le : q ≤ n := by nlinarith
    exact hnotprod ⟨q, n, hq_pos, hq_le, hn, le_refl n, by linarith⟩
  have hq_lt : q < n := by nlinarith
  let A1 : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal (fun i : Fin n => if i.val < q then (1 : K) else 0)
  let B1 : Matrix (Fin n) (Fin n) K := 1
  let A2 : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal (fun i : Fin n => if i.val = q then (1 : K) else 0)
  let B2 : Matrix (Fin n) (Fin n) K :=
    Matrix.diagonal (fun j : Fin n => if j.val < r then (1 : K) else 0)
  let t : Fin n → Fin n → Fin n → Fin n → K := fun i j k l =>
    A1 i k * B1 j l + A2 i k * B2 j l
  have hMrank : (matM t).rank = R1 := by
    let S : Finset (Fin n × Fin n) :=
      Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < q ∨ (p.1.val = q ∧ p.2.val < r))
    have hMeq : matM t = Matrix.diagonal (fun p : Fin n × Fin n => if p ∈ S then (1 : K) else 0) := by
      ext ⟨i, j⟩ ⟨k, l⟩
      simp only [matM, t, A1, B1, A2, B2, S, Matrix.diagonal_apply, Matrix.one_apply,
        Finset.mem_filter, Finset.mem_univ, true_and]
      by_cases hik : i = k <;> by_cases hjl : j = l
      · subst hik; subst hjl
        simp only [if_true]
        by_cases hiq : i.val < q
        · have hne : i.val ≠ q := ne_of_lt hiq
          simp [hiq, hne]
        · by_cases hieq : i.val = q
          · by_cases hjr : j.val < r
            · simp [hieq, hjr]
            · simp [hieq, hjr]
          · simp [hiq, hieq]
      · subst hik
        simp [hjl]
      · simp [hik]
      · simp [hik]
    rw [hMeq, rank_diag_indicator]
    have hS12 : S = (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < q)) ∪
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val = q ∧ p.2.val < r)) := by
      ext p; simp [S]
    have hdisj : Disjoint
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < q))
        (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val = q ∧ p.2.val < r)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
      omega
    rw [hS12, Finset.card_union_of_disjoint hdisj]
    have hc1 : (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < q)).card = q * n := by
      have hprod : Finset.univ.filter (fun p : Fin n × Fin n => p.1.val < q) =
          (Finset.univ.filter (fun i : Fin n => i.val < q)) ×ˢ (Finset.univ : Finset (Fin n)) := by
        ext ⟨i, j⟩; simp
      rw [hprod, Finset.card_product, Finset.card_univ, Fintype.card_fin]
      congr 1
      have hbij : Finset.univ.filter (fun i : Fin n => i.val < q) =
          (Finset.range q).attach.map
            ⟨fun x => ⟨x.1, lt_trans (Finset.mem_range.mp x.2) hq_lt⟩,
              fun x y h => Subtype.ext (congr_arg Fin.val h)⟩ := by
        ext i
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists]
        constructor
        · intro hi; exact ⟨i.val, Finset.mem_range.mpr hi, Fin.ext rfl⟩
        · rintro ⟨m, hm, rfl⟩; exact Finset.mem_range.mp hm
      rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
    have hc2 : (Finset.univ.filter (fun p : Fin n × Fin n => p.1.val = q ∧ p.2.val < r)).card = r := by
      have hbij : Finset.univ.filter (fun p : Fin n × Fin n => p.1.val = q ∧ p.2.val < r) =
          (Finset.range r).attach.map
            ⟨fun x => (⟨q, hq_lt⟩, ⟨x.1, lt_trans (Finset.mem_range.mp x.2) hr_lt⟩),
              fun x y h => Subtype.ext (congr_arg (fun p : Fin n × Fin n => p.2.val) h)⟩ := by
        ext ⟨i, j⟩
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_map,
          Finset.mem_attach, Subtype.exists]
        constructor
        · rintro ⟨hi, hj⟩
          exact ⟨j.val, Finset.mem_range.mpr hj, Prod.ext (Fin.ext hi.symm) (Fin.ext rfl)⟩
        · rintro ⟨m, hm, hmk⟩
          have hi : (⟨q, hq_lt⟩ : Fin n) = i := congr_arg Prod.fst hmk
          have hj : (⟨m, lt_trans (Finset.mem_range.mp hm) hr_lt⟩ : Fin n) = j :=
            congr_arg Prod.snd hmk
          exact ⟨(congr_arg Fin.val hi).symm, by rw [← hj]; exact Finset.mem_range.mp hm⟩
      rw [hbij, Finset.card_map, Finset.card_attach, Finset.card_range]
    rw [hc1, hc2, hdiv]
  refine ⟨t, hMrank, ?_⟩
  have hN_le : (matN t).rank ≤ 2 :=
    rank_add_outer_le_two (fun p : Fin n × Fin n => A1 p.1 p.2)
      (fun p : Fin n × Fin n => A2 p.1 p.2)
      (fun q : Fin n × Fin n => B1 q.1 q.2)
      (fun q : Fin n × Fin n => B2 q.1 q.2)
  have hN_ne0 : (matN t).rank ≠ 0 := by
    intro h0
    have hNt0 : matN t = 0 := (rank_eq_zero_iff _).mp h0
    have hMt0 : matM t = 0 := by
      ext ⟨i, j⟩ ⟨k, l⟩
      exact congr_fun (congr_fun hNt0 (i, k)) (j, l)
    have hM0 : (matM t).rank = 0 := (rank_eq_zero_iff _).mpr hMt0
    omega
  have hN_ne1 : (matN t).rank ≠ 1 := by
    intro h1
    obtain ⟨u, v, huv⟩ := rank_eq_one_iff_outer (matN t) h1
    let U : Matrix (Fin n) (Fin n) K := fun i k => u (i, k)
    let V : Matrix (Fin n) (Fin n) K := fun j l => v (j, l)
    have hM_kron : matM t = Matrix.of (fun (p q : Fin n × Fin n) => U p.1 q.1 * V p.2 q.2) := by
      ext ⟨i, j⟩ ⟨k, l⟩
      exact huv (i, k) (j, l)
    have hprod : U.rank * V.rank = R1 := by
      rw [← rank_kronecker U V, ← hM_kron, hMrank]
    have hU_le : U.rank ≤ n := by simpa [Fintype.card_fin] using rank_le_card U
    have hV_le : V.rank ≤ n := by simpa [Fintype.card_fin] using rank_le_card V
    have hU_pos : 1 ≤ U.rank := by
      by_contra h; push Not at h; interval_cases U.rank; omega
    have hV_pos : 1 ≤ V.rank := by
      by_contra h; push Not at h; interval_cases V.rank; omega
    exact hnotprod ⟨U.rank, V.rank, hU_pos, hU_le, hV_pos, hV_le, hprod⟩
  omega

private theorem main_proof : type_of% @OMA.S_mo_234405.main := by
  intro K _ n hn
  refine ⟨?_, ?_⟩
  · intro t
    rw [rank_eq_zero_iff, rank_eq_zero_iff]
    constructor
    · intro hM
      ext ⟨i, k⟩ ⟨j, l⟩
      exact congr_fun (congr_fun hM (i, j)) (k, l)
    · intro hN
      ext ⟨i, j⟩ ⟨k, l⟩
      exact congr_fun (congr_fun hN (i, k)) (j, l)
  · intro R1 hR1_lo hR1_hi
    refine ⟨?_, ?_, ?_⟩
    · refine ⟨exists_max_rankN hn hR1_lo hR1_hi, ?_⟩
      rintro r ⟨t, _, rfl⟩
      have hle := rank_le_card (matN t)
      simpa [Fintype.card_prod, Fintype.card_fin, sq] using hle
    · rintro ⟨a, b, ha1, han, hb1, hbn, hab⟩
      refine ⟨?_, ?_⟩
      · obtain ⟨t, hM, hN⟩ := exists_rankN_one (K := K) ha1 han hb1 hbn
        exact ⟨t, by rw [hM, hab], hN⟩
      · rintro r ⟨t, hM, rfl⟩
        by_contra h0
        have hr0 : (matN t).rank = 0 := by omega
        have hNt0 : matN t = 0 := (rank_eq_zero_iff _).mp hr0
        have hMt0 : matM t = 0 := by
          ext ⟨i, j⟩ ⟨k, l⟩
          exact congr_fun (congr_fun hNt0 (i, k)) (j, l)
        have hM0 : (matM t).rank = 0 := (rank_eq_zero_iff _).mpr hMt0
        omega
    · intro hnotprod
      refine ⟨exists_rankN_two hn hR1_lo hR1_hi hnotprod, ?_⟩
      rintro r ⟨t, hM, rfl⟩
      by_contra hlt
      have hle1 : (matN t).rank ≤ 1 := by omega
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with h0 | h1
      · have hNt0 : matN t = 0 := (rank_eq_zero_iff _).mp h0
        have hMt0 : matM t = 0 := by
          ext ⟨i, j⟩ ⟨k, l⟩
          exact congr_fun (congr_fun hNt0 (i, k)) (j, l)
        have hM0 : (matM t).rank = 0 := (rank_eq_zero_iff _).mpr hMt0
        omega
      · obtain ⟨u, v, huv⟩ := rank_eq_one_iff_outer (matN t) h1
        let U : Matrix (Fin n) (Fin n) K := fun i k => u (i, k)
        let V : Matrix (Fin n) (Fin n) K := fun j l => v (j, l)
        have hM_kron : matM t = Matrix.of (fun (p q : Fin n × Fin n) => U p.1 q.1 * V p.2 q.2) := by
          ext ⟨i, j⟩ ⟨k, l⟩
          exact huv (i, k) (j, l)
        have hprod : U.rank * V.rank = R1 := by
          rw [← rank_kronecker U V, ← hM_kron, hM]
        have hU_le : U.rank ≤ n := by simpa [Fintype.card_fin] using rank_le_card U
        have hV_le : V.rank ≤ n := by simpa [Fintype.card_fin] using rank_le_card V
        have hU_pos : 1 ≤ U.rank := by
          by_contra h; push Not at h; interval_cases U.rank; omega
        have hV_pos : 1 ≤ V.rank := by
          by_contra h; push Not at h; interval_cases V.rank; omega
        exact hnotprod ⟨U.rank, V.rank, hU_pos, hU_le, hV_pos, hV_le, hprod⟩

end OMA_mo_234405

theorem OMA.solution : type_of% @OMA.S_mo_234405.main := OMA_mo_234405.main_proof
