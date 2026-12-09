import OMAStatements.S_mo_156993

/-!
# Disproof of OMA.S_mo_156993.main

Refutes the claim for `κ = ℵ₀` and `μ = 2 ^ ℵ₀` (`κ < μ`). Choose a bijection
`eκ : ℕ ≃ κ.out` and two distinct values `y₀ ≠ y₁` in `μ.out`, and take `P ⊆ Coll κ μ`
to consist of all finite binary extensions indexed by `(y, l) : μ.out × List Bool`:
coordinate `eκ 0` takes value `y`, and coordinates `eκ (i + 1)` (`i < l.length`) take
`y₀` or `y₁` according to `l[i]`.

Then `#P = μ * ℵ₀ = μ`, and `P` is atomless and `< ℵ₀`-closed (every finite nonempty chain
in `P` is linearly ordered and thus has a least element). Yet `P` cannot be forcing
equivalent to `Coll κ μ`: fixing `a ∈ P` above `y₀` and pulling back `μ`-many incompatible
extensions of some `q` below `e a` would inject `μ.out` into the countable fiber
`{ b ∈ P | Compat (SubLE P) b a }`.
-/

open Cardinal

namespace OMA.P_mo_156993

open OMA.S_mo_156993

private lemma collLE_refl {κ μ : Cardinal.{0}} (p : Coll κ μ) : CollLE p p :=
  fun _ _ => rfl

private lemma collLE_trans {κ μ : Cardinal.{0}} {a b c : Coll κ μ}
    (hab : CollLE a b) (hbc : CollLE b c) : CollLE a c := by
  intro x hcx
  have hbx : b.1 x = c.1 x := hbc x hcx
  have hbne : b.1 x ≠ none := hbx ▸ hcx
  exact (hab x hbne).trans hbx

private lemma chain_has_bottom {A : Type} (r : A → A → Prop)
    (hrefl : ∀ x, r x x) (htrans : ∀ {x y z}, r x y → r y z → r x z)
    (S : Finset A) (hchain : IsChain r (S : Set A)) (hne : S.Nonempty) :
    ∃ b ∈ S, ∀ c ∈ S, r b c := by
  classical
  induction S using Finset.induction with
  | empty => simp at hne
  | @insert a s has ih =>
    by_cases hs : s.Nonempty
    · have hchain_s : IsChain r (s : Set A) :=
        hchain.mono (Finset.subset_insert a s)
      obtain ⟨m, hm, hm_le⟩ := ih hchain_s hs
      have ha_mem : a ∈ insert a s := Finset.mem_insert_self a s
      have hm_mem : m ∈ insert a s := Finset.mem_insert_of_mem hm
      by_cases ham : a = m
      · refine ⟨a, ha_mem, fun c hc => ?_⟩
        rcases Finset.mem_insert.mp hc with hca | hcs
        · rw [hca]; exact hrefl a
        · rw [ham]; exact hm_le c hcs
      · rcases hchain (Finset.mem_coe.mpr ha_mem) (Finset.mem_coe.mpr hm_mem) ham with hle | hle
        · refine ⟨a, ha_mem, fun c hc => ?_⟩
          rcases Finset.mem_insert.mp hc with hca | hcs
          · rw [hca]; exact hrefl a
          · exact htrans hle (hm_le c hcs)
        · refine ⟨m, hm_mem, fun c hc => ?_⟩
          rcases Finset.mem_insert.mp hc with hcm | hcs
          · rw [hcm]; exact hle
          · exact hm_le c hcs
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨a, Finset.mem_insert_self a ∅, fun c hc => ?_⟩
      rw [Finset.mem_insert] at hc
      rcases hc with hca | hc
      · rw [hca]; exact hrefl a
      · simp at hc

theorem main :
    ¬ (∀ κ μ : Cardinal.{0}, ℵ₀ ≤ κ → κ.IsRegular → κ < μ →
        ∀ P : Set (Coll κ μ), LtClosed κ (SubLE P) → #P = μ →
          ForcingEquiv (SubLE P) (@CollLE κ μ)) := by
  intro hclaim
  classical
  let κ : Cardinal.{0} := ℵ₀
  let μ : Cardinal.{0} := (2 : Cardinal.{0}) ^ ℵ₀
  have hκ_ge : ℵ₀ ≤ κ := le_rfl
  have hκ_reg : κ.IsRegular := isRegular_aleph0
  have hκμ : κ < μ := cantor ℵ₀
  have hmkκ : #ℕ = #κ.out := by simp [κ]
  obtain ⟨eκ⟩ := Cardinal.eq.mp hmkκ
  have h1μ : (1 : Cardinal.{0}) < μ := lt_trans one_lt_aleph0 hκμ
  have : Nontrivial μ.out := one_lt_iff_nontrivial.mp (by simpa using h1μ)
  obtain ⟨y₀, y₁, hy_ne⟩ := exists_pair_ne μ.out
  let mkFun : μ.out → List Bool → κ.out → Option μ.out := fun y l x =>
    match eκ.symm x with
    | 0 => some y
    | i + 1 => if h : i < l.length then some (if l[i] then y₀ else y₁) else none
  have hsupp_lt : ∀ (y : μ.out) (l : List Bool), #(supp (mkFun y l)) < ℵ₀ := by
    intro y l
    have hsub : supp (mkFun y l) ⊆ ↑(Finset.image eκ (Finset.range (l.length + 1))) := by
      intro x hx
      simp only [supp, Set.mem_ofPred_eq, ne_eq] at hx
      rw [Finset.mem_coe, Finset.mem_image]
      refine ⟨eκ.symm x, Finset.mem_range.mpr ?_, eκ.apply_symm_apply x⟩
      cases hcase : eκ.symm x with
      | zero => exact Nat.zero_lt_succ l.length
      | succ i =>
        simp only [mkFun, hcase] at hx
        by_cases hlt : i < l.length
        · exact Nat.succ_lt_succ hlt
        · exact False.elim (by simp [hlt] at hx)
    have hfin : (supp (mkFun y l)).Finite := (Finset.finite_toSet _).subset hsub
    exact Cardinal.lt_aleph0_iff_finite.mpr hfin
  let mkColl : μ.out × List Bool → Coll κ μ := fun p =>
    ⟨mkFun p.1 p.2, hsupp_lt p.1 p.2⟩
  have hmkColl_inj : Function.Injective mkColl := by
    rintro ⟨y, l⟩ ⟨y', l'⟩ h
    have hfun : mkFun y l = mkFun y' l' := congrArg Subtype.val h
    have hy : y = y' := by
      have h0 := congrFun hfun (eκ 0)
      simpa [mkFun] using h0
    have hlen : l.length = l'.length := by
      have hsub : ∀ (a : μ.out) (l₁ l₂ : List Bool) (a' : μ.out),
          mkFun a l₁ = mkFun a' l₂ → l₁.length ≤ l₂.length := by
        intro a l₁ l₂ a' heq
        by_contra hlt
        rw [not_le] at hlt
        have hi := congrFun heq (eκ (l₂.length + 1))
        simp only [mkFun, Equiv.symm_apply_apply, hlt, ↓reduceDIte, lt_irrefl] at hi
        exact Option.some_ne_none _ hi
      exact le_antisymm (hsub y l l' y' hfun) (hsub y' l' l y hfun.symm)
    have hl : l = l' := by
      apply List.ext_getElem hlen
      intro i hi₁ hi₂
      have hi := congrFun hfun (eκ (i + 1))
      simp only [mkFun, Equiv.symm_apply_apply, hi₁, hi₂, ↓reduceDIte, Option.some.injEq] at hi
      by_cases hb₁ : l[i] = true <;> by_cases hb₂ : l'[i] = true <;>
        simp only [hb₁, hb₂, ↓reduceIte] at hi ⊢
      · exact False.elim (hy_ne hi)
      · exact False.elim (hy_ne.symm hi)
    exact Prod.ext hy hl
  let P : Set (Coll κ μ) := Set.range mkColl
  have hlt : LtClosed κ (SubLE P) := by
    intro C hchain hC
    have hCfin : C.Finite := Cardinal.lt_aleph0_iff_finite.mp hC
    by_cases hne : C.Nonempty
    · have hSfin : hCfin.toFinset.Nonempty := by
        simpa [Set.Finite.toFinset_nonempty] using hne
      have hSchain : IsChain (SubLE P) (hCfin.toFinset : Set P) := by
        simpa using hchain
      obtain ⟨b, _, hb⟩ := chain_has_bottom (SubLE P)
        (fun a => collLE_refl a.1) (fun hab hbc => collLE_trans hab hbc)
        hCfin.toFinset hSchain hSfin
      exact ⟨b, fun c hc => hb c (hCfin.mem_toFinset.mpr hc)⟩
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      subst hne
      exact ⟨⟨mkColl (y₀, []), Set.mem_range_self _⟩, fun c hc => False.elim hc⟩
  have hcardP : #P = μ := by
    have heq : #(P : Type) = #(μ.out × List Bool) :=
      Cardinal.mk_congr (Equiv.ofInjective mkColl hmkColl_inj).symm
    have hlist : #(List Bool) = ℵ₀ := by
      apply le_antisymm Cardinal.mk_le_aleph0
      have hinj : Function.Injective (fun n : ℕ => List.replicate n true) := fun m n h => by
        simpa using congrArg List.length h
      have h := Cardinal.mk_le_of_injective hinj
      rwa [Cardinal.mk_nat] at h
    rw [heq, Cardinal.mk_prod, Cardinal.mk_out, hlist, Cardinal.lift_id, Cardinal.lift_id]
    exact Cardinal.mul_eq_left (le_of_lt hκμ) (le_of_lt hκμ) Cardinal.aleph0_ne_zero
  obtain ⟨R, rR, hRefl, hTrans, e, f, ⟨he_mono, he_incomp, he_dense⟩,
    ⟨hf_mono, hf_incomp, hf_dense⟩⟩ := hclaim κ μ hκ_ge hκ_reg hκμ P hlt hcardP
  let a : P := ⟨mkColl (y₀, []), Set.mem_range_self _⟩
  obtain ⟨q, hfq⟩ := hf_dense (e a)
  have hq_not_univ : supp q.1 ≠ Set.univ := by
    intro huniv
    have hqlt := q.2
    rw [huniv, Cardinal.mk_univ, Cardinal.mk_out] at hqlt
    exact lt_irrefl κ hqlt
  have hex : ∃ x₀ : κ.out, q.1 x₀ = none := by
    by_contra hnone
    push Not at hnone
    exact hq_not_univ (Set.eq_univ_iff_forall.mpr hnone)
  obtain ⟨x₀, hx₀⟩ := hex
  let qExt : μ.out → Coll κ μ := fun y =>
    ⟨fun x => if x = x₀ then some y else q.1 x, by
      have hsub : supp (fun x => if x = x₀ then some y else q.1 x) ⊆ insert x₀ (supp q.1) := by
        intro x hx
        simp only [supp, Set.mem_ofPred_eq, ne_eq] at hx
        by_cases hx_eq : x = x₀
        · left; exact hx_eq
        · right; simp only [supp, Set.mem_ofPred_eq, ne_eq]; simpa [hx_eq] using hx
      have hle1 : #(supp (fun x => if x = x₀ then some y else q.1 x)) ≤
          #(insert x₀ (supp q.1) : Set κ.out) := Cardinal.mk_le_mk_of_subset hsub
      have hle2 : #(insert x₀ (supp q.1) : Set κ.out) ≤ #(supp q.1) + 1 :=
        Cardinal.mk_insert_le
      have hlt_add : #(supp q.1) + 1 < ℵ₀ := Cardinal.add_lt_aleph0 q.2 Cardinal.one_lt_aleph0
      exact lt_of_le_of_lt (hle1.trans hle2) hlt_add⟩
  have hqExt_le : ∀ y, CollLE (qExt y) q := by
    intro y x hqx
    have hne : x ≠ x₀ := fun h => hqx (h ▸ hx₀)
    simp only [qExt, hne, ↓reduceIte]
  have hqExt_incomp : ∀ y y', y ≠ y' → ¬ Compat (@CollLE κ μ) (qExt y) (qExt y') := by
    intro y y' hyy' ⟨c, hcy, hcy'⟩
    have h1 := hcy x₀ (by simp [qExt])
    have h2 := hcy' x₀ (by simp [qExt])
    simp only [qExt, ↓reduceIte] at h1 h2
    exact hyy' (Option.some.inj (h1.symm.trans h2))
  choose b hb using fun y => he_dense (f (qExt y))
  have hb_inj : Function.Injective b := by
    intro y y' hby
    by_contra hyy'
    have hcin : ¬ Compat rR (f (qExt y)) (f (qExt y')) := hf_incomp _ _ (hqExt_incomp y y' hyy')
    have hcompat : Compat rR (e (b y)) (e (b y')) := by
      refine ⟨e (b y), hRefl _, ?_⟩
      rw [hby]
      exact hRefl _
    have hcompat_P : Compat (SubLE P) (b y) (b y') := by
      by_contra hnc
      exact he_incomp _ _ hnc hcompat
    obtain ⟨c, hcy, hcy'⟩ := hcompat_P
    exact hcin ⟨e c, hTrans (he_mono _ _ hcy) (hb y), hTrans (he_mono _ _ hcy') (hb y')⟩
  have hb_compat_a : ∀ y, Compat (SubLE P) (b y) a := by
    intro y
    by_contra hnc
    have hr : rR (e (b y)) (e a) := hTrans (hb y) (hTrans (hf_mono _ _ (hqExt_le y)) hfq)
    exact he_incomp _ _ hnc ⟨e (b y), hRefl _, hr⟩
  choose coord hcoord using fun y => (b y).2
  have hcoord_y0 : ∀ y, (coord y).1 = y₀ := by
    intro y
    obtain ⟨c, hcb, hca⟩ := hb_compat_a y
    have hca0 := hca (eκ 0) (by simp [a, mkColl, mkFun])
    have hby_eq : (b y).1 = mkColl (coord y) := (hcoord y).symm
    have hcb0 := hcb (eκ 0) (by simp [hby_eq, mkColl, mkFun])
    have heq0 : some (coord y).1 = some y₀ := by
      simpa [a, hby_eq, mkColl, mkFun] using hcb0.symm.trans hca0
    exact Option.some.inj heq0
  have hl_inj : Function.Injective (fun y => (coord y).2) := by
    intro y y' hl
    apply hb_inj
    apply Subtype.ext
    rw [← hcoord y, ← hcoord y']
    congr 1
    exact Prod.ext ((hcoord_y0 y).trans (hcoord_y0 y').symm) hl
  have hle_aleph0 : μ ≤ ℵ₀ := by
    have h1 := Cardinal.mk_le_of_injective hl_inj
    rw [Cardinal.mk_out] at h1
    exact le_trans h1 Cardinal.mk_le_aleph0
  exact not_le_of_gt hκμ hle_aleph0

end OMA.P_mo_156993

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_156993.main) :=
  OMA.P_mo_156993.main
