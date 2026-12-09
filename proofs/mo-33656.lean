import OMAStatements.S_mo_33656
import Mathlib

/-!
Disproof of mo-33656:

Following Tom Goodwillie's answer on MathOverflow, `Pro-Set_*` has no generator: given any small
directed diagram `G : I → Type`, set `K₀ := ℕ ⊕ (Σ i : I, G i)` and `S := (ℕ × K₀) → Bool`.
Let `J := Σ n : ℕ, Fin n → K₀ → Option S`, ordered by inclusion of covered subsets
`cov L = ⋃ i k, (L.2 i k).toSet ⊆ S`, and set `X L := Option { s : S // s ∉ cov L }`.
A Cantor diagonal `diag L : S` lies outside `cov L`, so `X` is nonzero; yet for any pro-morphism
`(idx, f) : G → X` nonzero at `L₀`, adjoining the single column `g₀(i, z) = f L₀ (trG h z)`
produces `L₁ ≥ L₀` whose compatibility at some `(i, z)` places the witness `s` both inside and
outside `cov L₁`.
-/

namespace MO33656Disproof

section Counterexample

variable (I : Type) (G : I → Type)

abbrev K₀ : Type := ℕ ⊕ (Σ i : I, G i)

abbrev S : Type := (ℕ × K₀ I G) → Bool

abbrev J : Type := Σ n : ℕ, Fin n → K₀ I G → Option (S I G)

def cov (L : J I G) : Set (S I G) :=
  { s : S I G | ∃ (i : Fin L.1) (k : K₀ I G), L.2 i k = some s }

def diag (L : J I G) : S I G :=
  fun p =>
    if h : p.1 < L.1 then
      match L.2 ⟨p.1, h⟩ p.2 with
      | some f => !f p
      | none => true
    else true

lemma diag_notMem_cov (L : J I G) : diag I G L ∉ cov I G L := by
  rintro ⟨i, k, hik⟩
  have hval : diag I G L (i.val, k) = !(diag I G L (i.val, k)) := by
    conv_lhs => unfold diag
    rw [dif_pos i.isLt]
    have hfin : (⟨i.val, i.isLt⟩ : Fin L.1) = i := Fin.eta i i.isLt
    rw [hfin, hik]
  cases hbool : diag I G L (i.val, k) <;> simp [hbool] at hval

end Counterexample

end MO33656Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_33656.main) := by
  classical
  rintro ⟨I, _instI, _hneI, _hdirI, G, _ptG, trG, _htr_refl, _htr_trans, _htr_pt, hgen⟩
  let K0 := MO33656Disproof.K₀ I G
  let S0 := MO33656Disproof.S I G
  let J0 := MO33656Disproof.J I G
  let cov0 : J0 → Set S0 := MO33656Disproof.cov I G
  let preJ : Preorder J0 :=
    { le := fun L₁ L₂ => cov0 L₁ ⊆ cov0 L₂
      le_refl := fun _ _ hs => hs
      le_trans := fun _ _ _ h1 h2 _ hs => h2 (h1 hs) }
  let X : J0 → Type := fun L => Option { s : S0 // s ∉ cov0 L }
  let ptX : ∀ L, X L := fun _ => none
  let trX : ∀ {L₁ L₂ : J0}, preJ.le L₁ L₂ → X L₂ → X L₁ :=
    fun h => Option.map fun ⟨s, hs⟩ => ⟨s, fun hm => hs (h hm)⟩
  have hJ_ne : Nonempty J0 := ⟨⟨0, Fin.elim0⟩⟩
  have hJ_dir : ∀ L₁ L₂ : J0, ∃ L₃ : J0, preJ.le L₁ L₃ ∧ preJ.le L₂ L₃ := by
    intro L₁ L₂
    let L₃ : J0 := ⟨L₁.1 + L₂.1, fun i =>
      if h : i.val < L₁.1 then L₁.2 ⟨i.val, h⟩
      else L₂.2 ⟨i.val - L₁.1, by omega⟩⟩
    refine ⟨L₃, ?_, ?_⟩
    · intro s ⟨i, k, hik⟩
      refine ⟨⟨i.val, Nat.lt_of_lt_of_le i.isLt (Nat.le_add_right _ _)⟩, k, ?_⟩
      simpa [L₃, dif_pos i.isLt] using hik
    · intro s ⟨j, k, hjk⟩
      refine ⟨⟨L₁.1 + j.val, Nat.add_lt_add_left j.isLt L₁.1⟩, k, ?_⟩
      have hnot : ¬(L₁.1 + j.val < L₁.1) := by omega
      have hfin : (⟨L₁.1 + j.val - L₁.1, by omega⟩ : Fin L₂.1) = j := Fin.ext (by simp)
      simpa [L₃, dif_neg hnot, hfin] using hjk
  have hX_refl : ∀ L x, trX (preJ.le_refl L) x = x := by
    intro L x
    cases x <;> rfl
  have hX_trans : ∀ {L₁ L₂ L₃ : J0} (h₁ : preJ.le L₁ L₂) (h₂ : preJ.le L₂ L₃) x,
      trX h₁ (trX h₂ x) = trX (preJ.le_trans L₁ L₂ L₃ h₁ h₂) x := by
    intro L₁ L₂ L₃ h₁ h₂ x
    cases x <;> rfl
  have hX_pt : ∀ {L₁ L₂ : J0} (h : preJ.le L₁ L₂), trX h (ptX L₂) = ptX L₁ := fun _ => rfl
  have hX_nz : ∃ L : J0, ∀ L' (h : preJ.le L L'), ∃ x : X L', trX h x ≠ ptX L := by
    refine ⟨⟨0, Fin.elim0⟩, fun L' _ => ?_⟩
    exact ⟨some ⟨MO33656Disproof.diag I G L', MO33656Disproof.diag_notMem_cov I G L'⟩,
      by simp [trX, ptX]⟩
  rcases hgen J0 preJ hJ_ne hJ_dir X ptX trX hX_refl hX_trans hX_pt hX_nz with
    ⟨idx, f, _hf_pt, hf_compat, L₀, hL₀_nz⟩
  let g₀ : K0 → Option S0 := fun k =>
    match k with
    | Sum.inl _ => none
    | Sum.inr ⟨i, z⟩ =>
      if h : idx L₀ ≤ i then Option.map Subtype.val (f L₀ (trG h z)) else none
  let L₁ : J0 := ⟨L₀.1 + 1, fun i => if h : i.val < L₀.1 then L₀.2 ⟨i.val, h⟩ else g₀⟩
  have hj : preJ.le L₀ L₁ := by
    intro s ⟨i, k, hik⟩
    refine ⟨⟨i.val, Nat.lt_succ_of_lt i.isLt⟩, k, ?_⟩
    simpa [L₁, dif_pos i.isLt] using hik
  rcases hf_compat hj with ⟨i, h₁, h₂, hcomm⟩
  rcases hL₀_nz i h₁ with ⟨z, hz_ne⟩
  have hcomm_z := hcomm z
  cases hfz : f L₀ (trG h₁ z) with
  | none => exact hz_ne hfz
  | some p =>
    rcases p with ⟨s, hs⟩
    have hs_in : s ∈ cov0 L₁ := by
      refine ⟨⟨L₀.1, Nat.lt_succ_self _⟩, Sum.inr ⟨i, z⟩, ?_⟩
      simp [L₁, g₀, dif_pos h₁, hfz]
    have hs_notin : s ∉ cov0 L₁ := by
      rw [hfz] at hcomm_z
      cases hf1z : f L₁ (trG h₂ z) with
      | none => simp [trX, hf1z] at hcomm_z
      | some q =>
        rcases q with ⟨s', hs'⟩
        rw [hf1z] at hcomm_z
        dsimp only [trX, Option.map_some] at hcomm_z
        have hss : s' = s := by
          injection hcomm_z with h1
          injection h1
        rw [← hss]
        exact hs'
    exact hs_notin hs_in
