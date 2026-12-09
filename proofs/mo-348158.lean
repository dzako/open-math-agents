import OMAStatements.S_mo_348158
import Mathlib

/-!
# Characterization of finite induced subgraphs of the n-dimensional rook graph

Proves `OMA.S_mo_348158.main` for any finite connected graph `G`:
- `(→)` Given an isometric embedding `f : V ↪ (Fin n → ℕ)` with `G.Adj u v ↔ ∃! i, f u i ≠ f v i`,
  color each edge `u ~ v` by the unique coordinate `i` where `f u i ≠ f v i`. Along any
  `deleteColor color i`-component, the `i`-th coordinate of `f` stays constant, yielding
  all three coloring conditions.
- `(←)` Given such a valid `n`-edge-coloring `color`, embed the quotient `Quotient (deleteColor color i)`
  into `ℕ` via `exists_injective_nat` for each color `i : Fin n`; the separation hypothesis makes
  the resulting coordinate map injective, and adjacency matches the unique separating color.
-/

open OMA.S_mo_348158

namespace OMA.P_mo_348158

private lemma forward_dir {n : ℕ} {V : Type} (G : SimpleGraph V)
    (f : V ↪ (Fin n → ℕ)) (hf : ∀ u v, G.Adj u v ↔ ∃! i, f u i ≠ f v i) :
    ∃ color : EdgeColoring G n,
      (∀ u v (h : G.Adj u v), color h.symm = color h) ∧
      (∀ u v, (∀ i, (deleteColor color i).r u v) → u = v) ∧
      (∀ u v, G.Adj u v ↔ ∃! i, ¬ (deleteColor color i).r u v) := by
  let color : EdgeColoring G n := fun u v h => Classical.choose ((hf u v).mp h).exists
  have hne : ∀ u v (h : G.Adj u v), f u (color h) ≠ f v (color h) :=
    fun u v h => Classical.choose_spec ((hf u v).mp h).exists
  have huniq : ∀ u v (h : G.Adj u v) j, f u j ≠ f v j → j = color h := by
    intro u v h j hj
    exact ((hf u v).mp h).unique hj (hne u v h)
  have hconst : ∀ i u v, (deleteColor color i).r u v → f u i = f v i := by
    intro i u v hr
    induction hr using Relation.EqvGen.rec with
    | rel a b hab =>
      rcases hab with ⟨h, hni⟩
      by_contra hfab
      exact hni (huniq a b h i hfab).symm
    | refl _ => rfl
    | symm _ _ _ ih => exact ih.symm
    | trans _ _ _ _ _ ih1 ih2 => exact ih1.trans ih2
  refine ⟨color, ?_, ?_, ?_⟩
  · intro u v h
    exact huniq u v h (color h.symm) (hne v u h.symm).symm
  · intro u v hAll
    apply f.injective
    ext i
    exact hconst i u v (hAll i)
  · intro u v
    constructor
    · intro h
      refine ⟨color h, fun hr => hne u v h (hconst (color h) u v hr), ?_⟩
      intro j hj
      by_contra hji
      exact hj (Relation.EqvGen.rel u v ⟨h, Ne.symm hji⟩)
    · rintro ⟨i₀, hi₀, huniq_del⟩
      refine (hf u v).mpr ⟨i₀, ?_, ?_⟩
      · by_contra heq
        have huv : u ≠ v := by
          rintro rfl
          exact hi₀ (Relation.EqvGen.refl u)
        have hdiff : ∃ j, f u j ≠ f v j := by
          by_contra hall
          apply huv
          apply f.injective
          ext j
          by_contra hne_j
          exact hall ⟨j, hne_j⟩
        rcases hdiff with ⟨j, hj⟩
        have hj_not : ¬ (deleteColor color j).r u v := fun hr => hj (hconst j u v hr)
        have hji : j = i₀ := huniq_del j hj_not
        subst hji
        exact hj heq
      · intro j hj
        exact huniq_del j fun hr => hj (hconst j u v hr)

private lemma backward_dir {n : ℕ} {V : Type} [Finite V] (G : SimpleGraph V)
    (color : EdgeColoring G n)
    (hsep : ∀ u v, (∀ i, (deleteColor color i).r u v) → u = v)
    (hadj : ∀ u v, G.Adj u v ↔ ∃! i, ¬ (deleteColor color i).r u v) :
    ∃ f : V ↪ (Fin n → ℕ), ∀ u v, G.Adj u v ↔ ∃! i, f u i ≠ f v i := by
  have hcount : ∀ i : Fin n, ∃ g : Quotient (deleteColor color i) → ℕ, Function.Injective g :=
    fun i => exists_injective_nat (Quotient (deleteColor color i))
  let g : (i : Fin n) → Quotient (deleteColor color i) → ℕ :=
    fun i => Classical.choose (hcount i)
  have hg : ∀ i, Function.Injective (g i) := fun i => Classical.choose_spec (hcount i)
  let fFun : V → Fin n → ℕ := fun u i => g i ⟦u⟧
  have hf_iff : ∀ u v i, fFun u i = fFun v i ↔ (deleteColor color i).r u v := by
    intro u v i
    dsimp [fFun]
    rw [(hg i).eq_iff]
    exact Quotient.eq (r := deleteColor color i)
  have hf_inj : Function.Injective fFun := by
    intro u v huv
    apply hsep u v
    intro i
    exact (hf_iff u v i).mp (congr_fun huv i)
  refine ⟨⟨fFun, hf_inj⟩, fun u v => ?_⟩
  rw [hadj u v]
  simp only [Function.Embedding.coeFn_mk]
  refine ⟨?_, ?_⟩
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, fun h => hi ((hf_iff u v i).mp h), fun j hj => hu j fun h => hj ((hf_iff u v j).mpr h)⟩
  · rintro ⟨i, hi, hu⟩
    refine ⟨i, fun h => hi ((hf_iff u v i).mpr h), fun j hj => hu j fun h => hj ((hf_iff u v j).mp h)⟩

end OMA.P_mo_348158

open OMA.S_mo_348158 OMA.P_mo_348158 in
theorem OMA.solution : type_of% @OMA.S_mo_348158.main := by
  intro n V _ G _
  constructor
  · rintro ⟨f, hf⟩
    exact forward_dir G f hf
  · rintro ⟨color, _, hsep, hadj⟩
    exact backward_dir G color hsep hadj
