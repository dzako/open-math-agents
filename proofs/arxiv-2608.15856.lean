import OMAStatements.S_arxiv_2608_15856
import Mathlib

namespace OMA.P_arxiv_2608_15856

theorem exists_gens {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedRing 𝒜] [IsNoetherian A A] :
    ∃ T : Finset A, (∀ t ∈ T, ∃ d, 0 < d ∧ t ∈ 𝒜 d) ∧
      ∀ n, 0 < n → ∀ x ∈ 𝒜 n, x ∈ Submodule.span A (T : Set A) := by
  let H : Set A := {a | ∃ d, 0 < d ∧ a ∈ 𝒜 d}
  have hfg : (Submodule.span A H).FG := IsNoetherian.noetherian _
  obtain ⟨T, hTH, hT⟩ := (Submodule.fg_span_iff_fg_span_finset_subset H).1 hfg
  refine ⟨T, fun t ht => hTH ht, fun n hn x hx => ?_⟩
  rw [← hT]
  exact Submodule.subset_span ⟨n, hn, hx⟩

theorem mul_mem_span {k A : Type*} [Field k] [Ring A] [Algebra k A] [DecidableEq A]
    (S T : Finset A) (y t : A) (hy : y ∈ Submodule.span k (S : Set A)) (ht : t ∈ T) :
    y * t ∈ Submodule.span k ((Finset.image₂ (· * ·) S T : Finset A) : Set A) := by
  have h1 : y * t ∈ (Submodule.span k (S : Set A)).map (LinearMap.mulRight k t) :=
    ⟨y, hy, rfl⟩
  rw [Submodule.map_span] at h1
  refine Submodule.span_mono ?_ h1
  rintro _ ⟨s, hs, rfl⟩
  simp only [Finset.coe_image₂]
  exact ⟨s, hs, t, ht, rfl⟩

theorem step {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedRing 𝒜] [IsNoetherian A A] [DecidableEq A]
    (T : Finset A) (hT : ∀ t ∈ T, ∃ d, 0 < d ∧ t ∈ 𝒜 d)
    (hspan : ∀ n, 0 < n → ∀ x ∈ 𝒜 n, x ∈ Submodule.span A (T : Set A))
    (n : ℕ) (S : Finset A) (hS : ∀ m ≤ n, 𝒜 m ≤ Submodule.span k (S : Set A)) :
    𝒜 (n + 1) ≤ Submodule.span k ((Finset.image₂ (· * ·) S T : Finset A) : Set A) := by
  intro x hx
  obtain ⟨f, -, hf⟩ := (Submodule.mem_span_finset).1 (hspan (n + 1) (Nat.succ_pos n) x hx)
  have hx' : x = (DirectSum.decompose 𝒜 x (n + 1) : A) :=
    (DirectSum.decompose_of_mem_same 𝒜 hx).symm
  rw [hx', ← hf, DirectSum.decompose_sum, DFinsupp.finsetSum_apply, Submodule.coe_sum]
  refine Submodule.sum_mem _ fun t ht => ?_
  obtain ⟨d, hd, htd⟩ := hT t ht
  rw [smul_eq_mul]
  rw [DirectSum.coe_decompose_mul_of_right_mem 𝒜 (n + 1) htd]
  split_ifs with hle
  · apply mul_mem_span S T _ t _ ht
    apply hS (n + 1 - d) (by omega)
    exact SetLike.coe_mem _
  · exact Submodule.zero_mem _

theorem main_aux {k A : Type*} [Field k] [Ring A] [Algebra k A]
    (𝒜 : ℕ → Submodule k A) [GradedRing 𝒜] [IsNoetherian A A]
    (h0 : (𝒜 0 : Set A) = Set.range (algebraMap k A))
    (T : Finset A) (hT : ∀ t ∈ T, ∃ d, 0 < d ∧ t ∈ 𝒜 d)
    (hspan : ∀ n, 0 < n → ∀ x ∈ 𝒜 n, x ∈ Submodule.span A (T : Set A)) :
    ∀ n, ∃ S : Finset A, (S : Set A) ⊆ Algebra.adjoin k (T : Set A) ∧
      ∀ m ≤ n, 𝒜 m ≤ Submodule.span k (S : Set A) := by
  intro n
  induction n with
  | zero =>
    refine ⟨{1}, ?_, ?_⟩
    · intro x hx
      simp only [Finset.coe_singleton, Set.mem_singleton_iff] at hx
      subst hx
      exact Subalgebra.one_mem _
    · intro m hm x hx
      have hm0 : m = 0 := by omega
      subst hm0
      have : x ∈ (𝒜 0 : Set A) := hx
      rw [h0] at this
      obtain ⟨c, rfl⟩ := this
      rw [Algebra.algebraMap_eq_smul_one]
      exact Submodule.smul_mem _ c (Submodule.subset_span (by simp))
  | succ n ih =>
    obtain ⟨S, hSB, hS⟩ := ih
    classical
    refine ⟨S ∪ Finset.image₂ (· * ·) S T, ?_, ?_⟩
    · intro x hx
      simp only [Finset.coe_union, Finset.coe_image₂, Set.mem_union] at hx
      rcases hx with hx | ⟨s, hs, t, ht, rfl⟩
      · exact hSB hx
      · exact Subalgebra.mul_mem _ (hSB hs) (Algebra.subset_adjoin ht)
    · intro m hm
      rcases Nat.lt_or_ge m (n + 1) with h | h
      · exact (hS m (by omega)).trans (Submodule.span_mono (by simp))
      · have : m = n + 1 := by omega
        subst this
        exact (step 𝒜 T hT hspan n S hS).trans (Submodule.span_mono (by simp))

theorem solution_main : type_of% @OMA.S_arxiv_2608_15856.main := by
  intro k A _ _ _ 𝒜 _ _ h0
  obtain ⟨T, hT, hspan⟩ := exists_gens 𝒜
  have key := main_aux 𝒜 h0 T hT hspan
  constructor
  · refine ⟨⟨T, ?_⟩⟩
    rw [eq_top_iff]
    have hle : ∀ i, 𝒜 i ≤ Subalgebra.toSubmodule (Algebra.adjoin k (T : Set A)) := by
      intro i
      obtain ⟨S, hSB, hS⟩ := key i
      refine (hS i le_rfl).trans ?_
      rw [Submodule.span_le]
      exact hSB
    have htop : iSup 𝒜 = ⊤ := (DirectSum.Decomposition.isInternal 𝒜).submodule_iSup_eq_top
    intro a _
    have : a ∈ Subalgebra.toSubmodule (Algebra.adjoin k (T : Set A)) := by
      have := iSup_le hle
      rw [htop] at this
      exact this Submodule.mem_top
    exact this
  · intro n
    obtain ⟨S, -, hS⟩ := key n
    exact Submodule.finiteDimensional_of_le (hS n le_rfl)

end OMA.P_arxiv_2608_15856

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_15856.main :=
  OMA.P_arxiv_2608_15856.solution_main
