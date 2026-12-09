import OMAStatements.S_mo_215178
import Mathlib

open OMA.S_mo_215178 Filter Topology

theorem m215178_zero_inv : ∀ x y : Simplex, RelationOnSimplex x y → ((x.1 = 0) = (y.1 = 0)) := by
  intro x y h
  unfold RelationOnSimplex half at h
  subst h
  apply propext
  constructor
  · intro hx; simp [hx]
  · intro hy; simp only at hy; linarith

noncomputable def m215178_pt (n : ℕ) : Simplex :=
  ⟨(1/2 : ℝ)^n, by constructor <;> [positivity; exact pow_le_one₀ (by norm_num) (by norm_num)]⟩

theorem m215178_cls (n : ℕ) : (Quot.mk _ (m215178_pt n) : Coequalizer) = Quot.mk _ (m215178_pt 0) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [← ih]
    symm
    apply Quot.sound
    unfold RelationOnSimplex half m215178_pt
    apply Subtype.ext
    simp only
    rw [pow_succ]; ring

theorem OMA.solution : type_of% @OMA.S_mo_215178.main := by
  intro hT
  have hcl : IsClosed ({Quot.mk _ (m215178_pt 0)} : Set Coequalizer) := isClosed_singleton
  have hpre : IsClosed ((Quot.mk RelationOnSimplex) ⁻¹' {Quot.mk _ (m215178_pt 0)}) :=
    hcl.preimage continuous_quot_mk
  let z : Simplex := ⟨0, by constructor <;> norm_num⟩
  have htend : Tendsto m215178_pt atTop (𝓝 z) := by
    rw [tendsto_subtype_rng]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  have hz : z ∈ (Quot.mk RelationOnSimplex) ⁻¹' {Quot.mk _ (m215178_pt 0)} :=
    hpre.mem_of_tendsto htend (Eventually.of_forall fun n => by
      simp only [Set.mem_preimage, Set.mem_singleton_iff]; exact m215178_cls n)
  simp only [Set.mem_preimage, Set.mem_singleton_iff] at hz
  have := congrArg (Quot.lift (fun x : Simplex => (x.1 = 0)) m215178_zero_inv) hz
  simp only [m215178_pt, z] at this
  have h1 : ((1/2 : ℝ)^0 = 0) := by rw [← this]; trivial
  norm_num at h1
