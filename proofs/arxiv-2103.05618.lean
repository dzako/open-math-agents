import OMAStatements.S_arxiv_2103_05618
import Mathlib

namespace OMA.S_arxiv_2103_05618

open MvPolynomial

private def expFinset : (n d : ℕ) → Finset (Fin n → ℕ)
  | 0, _ => {Fin.elim0}
  | n + 1, d =>
      (Finset.range (d + 1)).biUnion fun a =>
        (expFinset n (d - a)).image fun tail => Fin.cons (α := fun _ => ℕ) a tail

private lemma mem_expFinset {n d : ℕ} {α : Fin n → ℕ} :
    α ∈ expFinset n d ↔ ∑ k : Fin n, α k ≤ d := by
  induction n generalizing d with
  | zero =>
    simp only [expFinset, Finset.mem_singleton, Finset.univ_eq_empty, Finset.sum_empty, zero_le,
      iff_true]
    ext k; exact k.elim0
  | succ n ih =>
    simp only [expFinset, Finset.mem_biUnion, Finset.mem_range, Finset.mem_image]
    constructor
    · rintro ⟨a, ha, tail, htail, rfl⟩
      rw [Fin.sum_univ_succ]
      simp only [Fin.cons_zero, Fin.cons_succ]
      have hle := (ih.1 htail)
      omega
    · intro hle
      rw [Fin.sum_univ_succ] at hle
      refine ⟨α 0, by omega, fun k => α k.succ, ?_, ?_⟩
      · exact ih.2 (by omega)
      · ext k; refine Fin.cases ?_ ?_ k <;> simp

private lemma card_expFinset (n d : ℕ) : (expFinset n d).card = (n + d).choose d := by
  induction n generalizing d with
  | zero =>
    simp [expFinset]
  | succ n ih =>
    simp only [expFinset]
    have hdisj : Set.PairwiseDisjoint (↑(Finset.range (d + 1)) : Set ℕ)
        (fun a => (expFinset n (d - a)).image fun tail => Fin.cons (α := fun _ => ℕ) a tail) := by
      intro a _ b _ hab
      dsimp only [Function.onFun]
      rw [Finset.disjoint_left]
      intro α h1 h2
      rcases Finset.mem_image.1 h1 with ⟨t1, _, rfl⟩
      rcases Finset.mem_image.1 h2 with ⟨t2, _, hEq⟩
      have h0 := congrFun hEq 0
      simp at h0
      exact hab h0.symm
    rw [Finset.card_biUnion hdisj]
    have hcard : ∀ a ∈ Finset.range (d + 1),
        ((expFinset n (d - a)).image fun tail => Fin.cons (α := fun _ => ℕ) a tail).card = (n + (d - a)).choose (d - a) := by
      intro a _
      have hinj : Function.Injective (fun tail : Fin n → ℕ => Fin.cons (α := fun _ => ℕ) a tail) := by
        intro t1 t2 hEq
        ext k
        have := congrFun hEq k.succ
        simpa using this
      rw [Finset.card_image_of_injective _ hinj, ih (d - a)]
    rw [Finset.sum_congr rfl hcard]
    have hrefl := Finset.sum_range_reflect (fun r => (n + r).choose r) (d + 1)
    have hsum_eq : ∑ a ∈ Finset.range (d + 1), (n + (d - a)).choose (d - a) =
        ∑ r ∈ Finset.range (d + 1), (n + r).choose r := by
      rw [← hrefl]
      refine Finset.sum_congr rfl fun a ha => ?_
      have had : a ≤ d := Nat.lt_succ_iff.1 (Finset.mem_range.1 ha)
      have hsub : d + 1 - 1 - a = d - a := by omega
      rw [hsub]
    rw [hsum_eq]
    clear hdisj hcard hrefl hsum_eq
    induction d with
    | zero => simp
    | succ d ihd =>
      rw [Finset.sum_range_succ, ihd]
      have h1 : n + 1 + (d + 1) = (n + (d + 1)) + 1 := by omega
      have h2 : n + 1 + d = n + (d + 1) := by omega
      rw [h1, Nat.choose_succ_succ, h2, add_comm]

private theorem main_proof : ∀ (K : Type) [Field K], ∀ (n r d : ℕ) (V : Set (Fin n → K)),
    V.Finite → ∀ (f : MvPolynomial (Fin (r + 1) × Fin n) K),
    f.totalDegree ≤ d → ∀ i : Fin (r + 1),
      Module.finrank K (Submodule.span K
        (Set.range (flatteningColumn (V := V) f i))) ≤ (n + d).choose d := by
  intro K _ n r d V hV f hdeg i
  have : Finite V := hV.to_subtype
  let basisFun : (expFinset n d) → (V → K) := fun α x => ∏ k : Fin n, (x.val k) ^ (α.val k)
  let W : Submodule K (V → K) := Submodule.span K (Set.range basisFun)
  have hle : Submodule.span K (Set.range (flatteningColumn (V := V) f i)) ≤ W := by
    rw [Submodule.span_le]
    rintro _ ⟨y, rfl⟩
    by_cases hVne : V.Nonempty
    · obtain ⟨x0, hx0⟩ := hVne
      have hcol' : flatteningColumn (V := V) f i y =
          ∑ m ∈ f.support,
            (f.coeff m * ∏ p ∈ Finset.univ.filter (fun p : Fin (r + 1) × Fin n => p.1 ≠ i),
              ((Fin.insertNth (α := fun _ => V) i ⟨x0, hx0⟩ y p.1).val p.2) ^ (m p)) •
            (fun x : V => ∏ k : Fin n, (x.val k) ^ (m (i, k))) := by
        ext x
        simp only [flatteningColumn, eval_eq', Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        refine Finset.sum_congr rfl fun m _ => ?_
        rw [mul_assoc]
        congr 1
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun p : Fin (r + 1) × Fin n => p.1 = i),
          mul_comm]
        congr 1
        · refine Finset.prod_congr rfl fun p hp => ?_
          have hne : p.1 ≠ i := (Finset.mem_filter.1 hp).2
          obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hne
          rw [← hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
        · have himg : Finset.univ.filter (fun p : Fin (r + 1) × Fin n => p.1 = i) =
              Finset.univ.image (fun k : Fin n => (i, k)) := by
            ext ⟨j, k⟩
            simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and, Prod.mk.injEq]
            constructor
            · rintro rfl; exact ⟨k, rfl, rfl⟩
            · rintro ⟨k', rfl, rfl⟩; rfl
          rw [himg, Finset.prod_image (fun k1 _ k2 _ h => (Prod.mk.inj h).2)]
          refine Finset.prod_congr rfl fun k _ => ?_
          simp [Fin.insertNth_apply_same]
      rw [hcol']
      refine Submodule.sum_mem W fun m hm => Submodule.smul_mem W _ ?_
      have hα_mem : (fun k : Fin n => m (i, k)) ∈ expFinset n d := by
        rw [mem_expFinset]
        have hsum_le : ∑ k : Fin n, m (i, k) ≤ m.sum (fun _ e => e) := by
          rw [Finsupp.sum]
          have himg : (Finset.univ.filter fun k : Fin n => m (i, k) ≠ 0).image (fun k => (i, k)) ⊆ m.support := by
            intro p hp
            rcases Finset.mem_image.1 hp with ⟨k, hk, rfl⟩
            exact Finsupp.mem_support_iff.2 (Finset.mem_filter.1 hk).2
          calc ∑ k : Fin n, m (i, k)
              = ∑ k ∈ Finset.univ.filter (fun k : Fin n => m (i, k) ≠ 0), m (i, k) := by
                symm; exact Finset.sum_subset (Finset.filter_subset _ _) (fun k _ hk => by
                  simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hk; exact hk)
            _ = ∑ p ∈ (Finset.univ.filter fun k : Fin n => m (i, k) ≠ 0).image (fun k => (i, k)), m p := by
                rw [Finset.sum_image (fun k1 _ k2 _ h => (Prod.mk.inj h).2)]
            _ ≤ ∑ p ∈ m.support, m p := Finset.sum_le_sum_of_subset himg
        have hmd : m.sum (fun _ e => e) ≤ f.totalDegree := by
          rw [MvPolynomial.totalDegree]
          exact Finset.le_sup (f := fun s => s.sum fun _ e => e) hm
        exact le_trans hsum_le (le_trans hmd hdeg)
      exact Submodule.subset_span ⟨⟨fun k => m (i, k), hα_mem⟩, rfl⟩
    · have hzero : flatteningColumn (V := V) f i y = 0 := by
        ext x; exact absurd ⟨x.val, x.2⟩ hVne
      rw [hzero]
      exact Submodule.zero_mem W
  have h1 : Module.finrank K (Submodule.span K (Set.range (flatteningColumn (V := V) f i))) ≤
      Module.finrank K W := Submodule.finrank_mono hle
  have h2 : Module.finrank K W ≤ Fintype.card (expFinset n d) := finrank_range_le_card basisFun
  rw [Fintype.card_coe, card_expFinset] at h2
  exact le_trans h1 h2

end OMA.S_arxiv_2103_05618

theorem OMA.solution : type_of% @OMA.S_arxiv_2103_05618.main := OMA.S_arxiv_2103_05618.main_proof
