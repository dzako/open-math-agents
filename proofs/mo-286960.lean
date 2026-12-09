import OMAStatements.S_mo_286960
import Mathlib

/-! Every invertible matrix over F2 is a product of transvections (Gaussian elimination, the
diagonal part is forced to be 1). A shortest word has pairwise distinct prefix products, so its
length is below the number of matrices. If some index is never the row index of a gate, that row
of the product is the identity row, which forces multiplication by r to be the identity. -/

open Matrix

namespace OMA.P286960

open OMA.S_mo_286960

lemma zmod2_cases (c : ZMod 2) : c = 0 ∨ c = 1 := by
  revert c; decide

/-- Turn a transvection structure into a list of at most one gate. -/
def toGates {n : ℕ} (t : TransvectionStruct (Fin n) (ZMod 2)) : List (Gate n) :=
  if t.c = 0 then [] else [⟨(t.i, t.j), t.hij⟩]

lemma toGates_prod {n : ℕ} (t : TransvectionStruct (Fin n) (ZMod 2)) :
    ((toGates t).map gateMatrix).prod = t.toMatrix := by
  unfold toGates
  rcases zmod2_cases t.c with h | h
  · simp [h, TransvectionStruct.toMatrix]
  · have h1 : t.c ≠ 0 := by rw [h]; decide
    simp [gateMatrix, TransvectionStruct.toMatrix, h]

lemma flatMap_prod {n : ℕ} (L : List (TransvectionStruct (Fin n) (ZMod 2))) :
    ((L.flatMap toGates).map gateMatrix).prod = (L.map TransvectionStruct.toMatrix).prod := by
  induction L with
  | nil => simp
  | cons t L ih =>
    rw [List.flatMap_cons, List.map_append, List.prod_append, ih, toGates_prod]
    simp

lemma exists_word {n : ℕ} (M : Matrix (Fin n) (Fin n) (ZMod 2)) (hM : M.det ≠ 0) :
    ∃ l : List (Gate n), (l.map gateMatrix).prod = M := by
  obtain ⟨L, L', D, hD⟩ := Pivot.exists_list_transvec_mul_diagonal_mul_list_transvec M
  have hdet : M.det = ∏ i, D i := by
    rw [hD, det_mul, det_mul, TransvectionStruct.det_toMatrix_prod, TransvectionStruct.det_toMatrix_prod, det_diagonal]
    simp
  have hD1 : D = 1 := by
    funext i
    rcases zmod2_cases (D i) with h | h
    · exfalso; apply hM; rw [hdet]; exact Finset.prod_eq_zero (Finset.mem_univ i) h
    · simpa using h
  refine ⟨L.flatMap toGates ++ L'.flatMap toGates, ?_⟩
  rw [List.map_append, List.prod_append, flatMap_prod, flatMap_prod, hD, hD1,
    show diagonal (1 : Fin n → ZMod 2) = 1 from diagonal_one, mul_one]

lemma row_of_not_source {n : ℕ} (k : Fin n) (m : List (Gate n))
    (hm : ∀ g ∈ m, g.val.1 ≠ k) (j : Fin n) :
    (m.map gateMatrix).prod k j = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) k j := by
  induction m with
  | nil => simp
  | cons g m ih =>
    rw [List.map_cons, List.prod_cons, gateMatrix,
      transvection_mul_apply_of_ne _ _ _ _ (fun h => hm g (by simp) h.symm)]
    exact ih (fun g' hg' => hm g' (by simp [hg']))

lemma scalar_det_ne {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F) (hr : r ≠ 0) : (scalarMatrix b r).det ≠ 0 := by
  have hmul : scalarMatrix b r * scalarMatrix b r⁻¹ = 1 := by
    unfold scalarMatrix
    rw [← LinearMap.toMatrix_comp, ← LinearMap.toMatrix_id b]
    congr 1
    ext x
    simp [mul_inv_cancel_left₀ hr]
  intro h
  have := congrArg det hmul
  rw [det_mul, h, zero_mul, det_one] at this
  exact zero_ne_one this

lemma scalar_row {n : ℕ} {F : Type*} [Field F] [Algebra (ZMod 2) F]
    (b : Module.Basis (Fin n) (ZMod 2) F) (r : F) (hr : r ≠ 1) (k : Fin n)
    (h : ∀ j, scalarMatrix b r k j = (1 : Matrix (Fin n) (Fin n) (ZMod 2)) k j) : False := by
  have hlin : (b.coord k).comp (LinearMap.mulLeft (ZMod 2) r) = b.coord k := by
    apply b.ext
    intro j
    have := h j
    simp only [scalarMatrix, LinearMap.toMatrix_apply] at this
    simp only [LinearMap.comp_apply, Module.Basis.coord_apply]
    rw [this, Module.Basis.repr_self, one_apply, Finsupp.single_apply]
    by_cases hkj : k = j
    · subst hkj; simp
    · simp [hkj, Ne.symm hkj]
  have hsub : r - 1 ≠ 0 := sub_ne_zero.mpr hr
  have h1 := LinearMap.congr_fun hlin ((r - 1)⁻¹ * b k)
  simp only [LinearMap.comp_apply, LinearMap.mulLeft_apply, Module.Basis.coord_apply] at h1
  have h2 : r * ((r - 1)⁻¹ * b k) = (r - 1)⁻¹ * b k + b k := by
    field_simp
    ring
  rw [h2, map_add, Finsupp.add_apply, Module.Basis.repr_self, Finsupp.single_eq_same] at h1
  have : (1 : ZMod 2) = 0 := by linear_combination h1
  exact one_ne_zero this

end OMA.P286960

open OMA.P286960 OMA.S_mo_286960 in
theorem OMA.solution : type_of% @OMA.S_mo_286960.main := by
  intro n F _ _ b r hr
  set S := scalarMatrix b r with hS
  have hex : ∃ k, ∃ m : List (Gate n), (m.map gateMatrix).prod = S ∧ m.length = k := by
    obtain ⟨l, hl⟩ := exists_word S (scalar_det_ne b r hr)
    exact ⟨l.length, l, hl, rfl⟩
  classical
  obtain ⟨l, hl, hlen⟩ := Nat.find_spec hex
  have hmin : ∀ m : List (Gate n), (m.map gateMatrix).prod = S → l.length ≤ m.length := by
    intro m hm
    rw [hlen]
    exact Nat.find_min' hex ⟨m, hm, rfl⟩
  refine ⟨l, hl, ?_, hmin, ?_⟩
  · by_contra hcon
    push Not at hcon
    let f : Fin (l.length + 1) → Matrix (Fin n) (Fin n) (ZMod 2) :=
      fun a => ((l.take a).map gateMatrix).prod
    have hcard : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) < Fintype.card (Fin (l.length + 1)) := by
      simp only [Fintype.card_fin]
      have : Fintype.card (Matrix (Fin n) (Fin n) (ZMod 2)) = 2 ^ (n * n) := by
        show Fintype.card (Fin n → Fin n → ZMod 2) = 2 ^ (n * n)
        simp only [Fintype.card_fun, ZMod.card, Fintype.card_fin, ← pow_mul]
      omega
    obtain ⟨a, c, hac, hfa⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
    wlog hlt : (a : ℕ) < c generalizing a c
    · exact this c a hac.symm hfa.symm (by
        have : (a : ℕ) ≠ c := fun h => hac (Fin.ext h)
        omega)
    let m := l.take a ++ l.drop c
    have hm : (m.map gateMatrix).prod = S := by
      rw [← hl]
      conv_rhs => rw [← List.take_append_drop c l]
      simp only [m, List.map_append, List.prod_append]
      have : ((l.take a).map gateMatrix).prod = ((l.take c).map gateMatrix).prod := hfa
      rw [this]
    have := hmin m hm
    simp only [m, List.length_append, List.length_take, List.length_drop] at this
    have hc := c.isLt
    omega
  · intro hr1
    have hall : ∀ k : Fin n, k ∈ (l.map (fun g => g.val.1)).toFinset := by
      intro k
      by_contra hk
      apply scalar_row b r hr1 k
      intro j
      rw [← hS, ← hl]
      apply row_of_not_source
      intro g hg hgk
      apply hk
      rw [List.mem_toFinset, List.mem_map]
      exact ⟨g, hg, hgk⟩
    have h1 : (Finset.univ : Finset (Fin n)) ⊆ (l.map (fun g => g.val.1)).toFinset :=
      fun k _ => hall k
    have h2 := Finset.card_le_card h1
    rw [Finset.card_univ, Fintype.card_fin] at h2
    have h3 := List.toFinset_card_le (l.map (fun g => g.val.1))
    rw [List.length_map] at h3
    omega
