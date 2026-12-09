import OMAStatements.S_arxiv_2608_22730
import Mathlib

namespace OMA.P_arxiv_2608_22730

open OMA.S_arxiv_2608_22730

def symF (d : ℕ) : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ) →ₗ[ℝ] Matrix (Fin d) (Fin d) ℝ :=
  LinearMap.mk₂ ℝ (fun x y => Matrix.vecMulVec x y + Matrix.vecMulVec y x)
    (by intros; ext; simp [Matrix.vecMulVec_apply]; ring)
    (by intros; ext; simp [Matrix.vecMulVec_apply]; ring)
    (by intros; ext; simp [Matrix.vecMulVec_apply]; ring)
    (by intros; ext; simp [Matrix.vecMulVec_apply]; ring)

lemma symF_apply {d : ℕ} (x y : Fin d → ℝ) :
    symF d x y = Matrix.vecMulVec x y + Matrix.vecMulVec y x := rfl

lemma forward {d : ℕ} (T : Affine.Simplex ℝ (Fin d → ℝ) d) (A : Matrix (Fin d) (Fin d) ℝ)
    (h : A ∈ Submodule.span ℝ (edgeTensors T)) : A.IsSymm := by
  induction h using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨i, j, -, rfl⟩ := hx
    unfold Matrix.IsSymm
    exact Matrix.transpose_vecMulVec _ _
  | zero => exact Matrix.isSymm_zero
  | add x y _ _ hx hy => exact hx.add hy
  | smul a x _ hx => exact hx.smul a

lemma pair_mem {d : ℕ} (T : Affine.Simplex ℝ (Fin d → ℝ) d)
    (i j : {x : Fin (d + 1) // x ≠ 0}) :
    symF d (T.points i - T.points 0) (T.points j - T.points 0) ∈
      Submodule.span ℝ (edgeTensors T) := by
  have hmem : ∀ a b : Fin (d + 1), a ≠ b →
      Matrix.vecMulVec (T.points a - T.points b) (T.points a - T.points b) ∈
        Submodule.span ℝ (edgeTensors T) :=
    fun a b hab => Submodule.subset_span ⟨a, b, hab, rfl⟩
  have hi := hmem i 0 i.2
  have hj := hmem j 0 j.2
  by_cases hij : (i : Fin (d + 1)) = j
  · rw [← hij]
    have e : symF d (T.points i - T.points 0) (T.points i - T.points 0) =
        (2 : ℝ) • Matrix.vecMulVec (T.points i - T.points 0) (T.points i - T.points 0) := by
      rw [symF_apply, two_smul]
    rw [e]
    exact Submodule.smul_mem _ _ hi
  · have hk := hmem i j hij
    have e : symF d (T.points i - T.points 0) (T.points j - T.points 0) =
        Matrix.vecMulVec (T.points i - T.points 0) (T.points i - T.points 0) +
          Matrix.vecMulVec (T.points j - T.points 0) (T.points j - T.points 0) -
          Matrix.vecMulVec (T.points i - T.points j) (T.points i - T.points j) := by
      ext a b
      simp only [symF_apply, Matrix.add_apply, Matrix.sub_apply, Matrix.vecMulVec_apply,
        Pi.sub_apply]
      ring
    rw [e]
    exact Submodule.sub_mem _ (Submodule.add_mem _ hi hj) hk

lemma span_top {d : ℕ} (T : Affine.Simplex ℝ (Fin d → ℝ) d) :
    Submodule.span ℝ
      (Set.range (fun i : {x : Fin (d + 1) // x ≠ 0} => T.points i - T.points 0)) = ⊤ := by
  have hli := (affineIndependent_iff_linearIndependent_vsub ℝ T.points 0).1 T.independent
  simp only [vsub_eq_sub] at hli
  apply hli.span_eq_top_of_card_eq_finrank'
  simp

lemma all_mem {d : ℕ} (T : Affine.Simplex ℝ (Fin d → ℝ) d) (x y : Fin d → ℝ) :
    symF d x y ∈ Submodule.span ℝ (edgeTensors T) := by
  have h1 : ∀ (i : {x : Fin (d + 1) // x ≠ 0}) (y : Fin d → ℝ),
      symF d (T.points i - T.points 0) y ∈ Submodule.span ℝ (edgeTensors T) := by
    intro i y
    have hle : Submodule.span ℝ
        (Set.range (fun i : {x : Fin (d + 1) // x ≠ 0} => T.points i - T.points 0)) ≤
        (Submodule.span ℝ (edgeTensors T)).comap (symF d (T.points i - T.points 0)) := by
      rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      exact pair_mem T i j
    rw [span_top T] at hle
    exact hle Submodule.mem_top
  have hle : Submodule.span ℝ
      (Set.range (fun i : {x : Fin (d + 1) // x ≠ 0} => T.points i - T.points 0)) ≤
      (Submodule.span ℝ (edgeTensors T)).comap ((symF d).flip y) := by
    rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact h1 j y
  rw [span_top T] at hle
  exact hle Submodule.mem_top

lemma sym_decomp {d : ℕ} (A : Matrix (Fin d) (Fin d) ℝ) (hA : A.IsSymm) :
    A = ∑ a : Fin d, symF d (Pi.single a 1) ((1 / 2 : ℝ) • A a) := by
  ext r s
  have hrs : A s r = A r s := by
    have := congrFun (congrFun hA r) s
    simpa using this
  simp [symF_apply, Matrix.sum_apply, Matrix.vecMulVec_apply, Pi.single_apply,
    Finset.sum_add_distrib, hrs]
  ring

theorem solution_main : type_of% @OMA.S_arxiv_2608_22730.main := by
  intro d _ T A
  constructor
  · exact forward T A
  · intro hA
    rw [sym_decomp A hA]
    exact Submodule.sum_mem _ (fun a _ => all_mem T _ _)

end OMA.P_arxiv_2608_22730

theorem OMA.solution : type_of% @OMA.S_arxiv_2608_22730.main :=
  OMA.P_arxiv_2608_22730.solution_main
