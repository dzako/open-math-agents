import OMAStatements.S_mo_331681
import Mathlib

open OMA.S_mo_331681

theorem OMA.mo331681_bd_single {k F : Type*} [Field k] (n : ℕ) (a : F) (t : Tuples F (n + 1))
    (c : k) : boundary (k := k) (F := F) (n + 1) (Finsupp.single (a, t) c) =
      c • (Finsupp.single t 1 - prepend a (boundary n (Finsupp.single t 1))) := by
  rw [show boundary (k := k) (F := F) (n + 1) = Finsupp.linearCombination k
      (fun t : F × Tuples F (n + 1) => Finsupp.single t.2 (1 : k) -
        prepend t.1 (boundary n (Finsupp.single t.2 1))) by rw [boundary]]
  rw [Finsupp.linearCombination_single]

theorem OMA.mo331681_prepend_single {k F : Type*} [Field k] {n : ℕ} (a : F) (t : Tuples F n)
    (c : k) : prepend (k := k) a (Finsupp.single t c) = Finsupp.single (a, t) c := by
  simp [prepend, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem OMA.mo331681_P {k F : Type*} [Field k] (n : ℕ) (a : F) :
    (boundary (k := k) (F := F) (n + 1)).comp (prepend a) =
      LinearMap.id - (prepend a).comp (boundary n) := by
  apply Finsupp.lhom_ext
  intro t c
  simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply]
  rw [OMA.mo331681_prepend_single, OMA.mo331681_bd_single]
  have : (Finsupp.single t c : Chains k F (n + 1)) = c • Finsupp.single t 1 := by
    rw [Finsupp.smul_single, smul_eq_mul, mul_one]
  rw [this, map_smul, map_smul, smul_sub]

theorem OMA.mo331681_P0 {k F : Type*} [Field k] (a : F) :
    (boundary (k := k) (F := F) 0).comp (prepend a) = LinearMap.id := by
  apply Finsupp.lhom_ext
  intro u c
  rw [LinearMap.comp_apply, OMA.mo331681_prepend_single (n := 0)]
  simp only [LinearMap.id_apply, boundary, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

theorem OMA.mo331681_dd {k F : Type*} [Field k] :
    ∀ n : ℕ, (boundary (k := k) (F := F) n).comp (boundary (n + 1)) = 0 := by
  intro n
  induction n with
  | zero =>
    apply Finsupp.lhom_ext
    rintro ⟨a, t⟩ c
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [OMA.mo331681_bd_single 0 a t c, map_smul, map_sub]
    have := congrArg (fun f => f (boundary (k := k) (F := F) 0 (Finsupp.single t 1)))
      (OMA.mo331681_P0 (k := k) (F := F) a)
    simp only [LinearMap.comp_apply, LinearMap.id_apply] at this
    rw [this, sub_self, smul_zero]
  | succ n ih =>
    apply Finsupp.lhom_ext
    rintro ⟨a, t⟩ c
    simp only [LinearMap.comp_apply, LinearMap.zero_apply]
    rw [OMA.mo331681_bd_single (n + 1) a t c, map_smul, map_sub]
    have := congrArg (fun f => f (boundary (k := k) (F := F) (n + 1) (Finsupp.single t 1)))
      (OMA.mo331681_P (k := k) (F := F) n a)
    simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at this
    rw [this]
    have h2 := congrArg (fun f => f (Finsupp.single t 1)) ih
    simp only [LinearMap.comp_apply, LinearMap.zero_apply] at h2
    rw [h2, map_zero, sub_zero, sub_self, smul_zero]

theorem OMA.solution : type_of% @OMA.S_mo_331681.main := by
  intro k B C _ _ _ π hπ c F
  obtain ⟨b, hb⟩ := hπ c
  let a0 : F := ⟨b, hb⟩
  refine ⟨fun y => ⟨prepend a0 y, ?_⟩, fun n => ?_⟩
  · have := congrArg (fun f => f y) (OMA.mo331681_P0 (k := k) (F := F) a0)
    simpa using this
  · apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rw [LinearMap.mem_ker]
      have := congrArg (fun f => f x) (OMA.mo331681_dd (k := k) (F := F) n)
      simpa using this
    · intro x hx
      rw [LinearMap.mem_ker] at hx
      refine ⟨prepend a0 x, ?_⟩
      have := congrArg (fun f => f x) (OMA.mo331681_P (k := k) (F := F) n a0)
      simp only [LinearMap.comp_apply, LinearMap.sub_apply, LinearMap.id_apply] at this
      rw [this, hx, map_zero, sub_zero]
