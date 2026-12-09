import OMAStatements.S_mo_124540
import Mathlib

theorem YR {K P E : Type} [Field K] [Fintype E] [DecidableEq E] [DecidableEq P] {V : P → Type}
    [∀ v, AddCommGroup (V v)] [∀ v, Module K (V v)] (s t : E → P)
    (f : ∀ e, V (s e) →ₗ[K] V (t e)) (e : E) (y : V (s e)) :
    OMA.S_mo_124540.relations s t f (Pi.single e y) =
      LinearMap.single K V (s e) y - LinearMap.single K V (t e) (f e y) := by
  unfold OMA.S_mo_124540.relations
  rw [LinearMap.sum_apply, Finset.sum_eq_single e]
  · simp
  · intro e' _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

theorem YB {K P : Type} [Field K] [Fintype P] [DecidableEq P] {V : P → Type}
    [∀ v, AddCommGroup (V v)] [∀ v, Module K (V v)] {W : Type} [AddCommGroup W] [Module K W]
    (b : ∀ v, V v →ₗ[K] W) (v : P) (y : V v) :
    (∑ w, b w ∘ₗ LinearMap.proj w) (LinearMap.single K V v y) = b v y := by
  rw [LinearMap.sum_apply, Finset.sum_eq_single v]
  · simp
  · intro w _ hne
    simp [Pi.single_eq_of_ne hne]
  · simp

theorem OMA.solution : type_of% @OMA.S_mo_124540.main := by
  intro K P E _ _ _ _ V _ _ s t f W _ _
  classical
  constructor
  · intro a
    let A : W →ₗ[K] (∀ v, V v) := LinearMap.pi a
    constructor
    · intro hcomp
      have hmem : ∀ w, A w ∈ (OMA.S_mo_124540.constraints s t f).ker := by
        intro w
        rw [LinearMap.mem_ker]
        funext e
        have := LinearMap.congr_fun (hcomp e) w
        simp only [LinearMap.comp_apply] at this
        simp [OMA.S_mo_124540.constraints, A, this]
      refine ⟨A.codRestrict _ hmem, fun v => ?_, fun u' hu' => ?_⟩
      · ext w; rfl
      · apply LinearMap.ext; intro w; apply Subtype.ext; funext v
        have := LinearMap.congr_fun (hu' v) w
        simpa [A] using this
    · rintro ⟨u, hu, _⟩ e
      ext w
      have hm := LinearMap.mem_ker.1 (u w).2
      have he := congrFun hm e
      have h1 := LinearMap.congr_fun (hu (s e)) w
      have h2 := LinearMap.congr_fun (hu (t e)) w
      simp only [LinearMap.comp_apply, Submodule.subtype_apply, LinearMap.proj_apply] at h1 h2
      simp only [OMA.S_mo_124540.constraints, LinearMap.pi_apply, LinearMap.sub_apply,
        LinearMap.comp_apply, LinearMap.proj_apply, Pi.zero_apply] at he
      have he' := sub_eq_zero.1 he
      simp only [LinearMap.comp_apply]
      convert he' using 1
      · exact congrArg (f e) h1.symm
      · exact h2.symm
  · intro b
    obtain ⟨B, hB⟩ : ∃ B : (∀ v, V v) →ₗ[K] W, ∀ v y, B (LinearMap.single K V v y) = b v y :=
      ⟨_, YB b⟩
    constructor
    · intro hcomp
      have hle : (OMA.S_mo_124540.relations s t f).range ≤ LinearMap.ker B := by
        rintro _ ⟨x, rfl⟩
        rw [LinearMap.mem_ker]
        unfold OMA.S_mo_124540.relations
        rw [LinearMap.sum_apply, map_sum]
        apply Finset.sum_eq_zero
        intro e _
        simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.proj_apply, map_sub, hB]
        have := LinearMap.congr_fun (hcomp e) (x e)
        simp only [LinearMap.comp_apply] at this
        rw [this, sub_self]
      refine ⟨(OMA.S_mo_124540.relations s t f).range.liftQ B hle, fun v => ?_, fun u' hu' => ?_⟩
      · ext y; simpa using hB v y
      · apply Submodule.linearMap_qext
        apply LinearMap.pi_ext'
        intro v
        rw [LinearMap.comp_assoc, hu' v]
        ext y; simpa using (hB v y).symm
    · rintro ⟨u, hu, _⟩ e
      ext y
      have h1 := LinearMap.congr_fun (hu (s e)) y
      have h2 := LinearMap.congr_fun (hu (t e)) (f e y)
      simp only [LinearMap.comp_apply] at h1 h2
      have h0 : (OMA.S_mo_124540.relations s t f).range.mkQ
          (OMA.S_mo_124540.relations s t f (Pi.single e y)) = 0 := by
        rw [Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
        exact LinearMap.mem_range_self _ _
      rw [YR, map_sub] at h0
      have h3 := congrArg u h0
      rw [map_sub, map_zero, h1, h2] at h3
      simp only [LinearMap.comp_apply]
      exact (sub_eq_zero.1 h3).symm
